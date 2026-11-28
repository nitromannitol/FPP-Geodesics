/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.WallShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.SelectedCode
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Transitions
import Mathlib.Tactic

/-! # Covariance of the relative link selection under the slot shift

By `WallShift.lean`, at the shifted world the walls `J, J + 1` of a world `w` of direction `o` are
the walls `J + k, J + k + 1` of the shifted world `w'`, translated back by `z₀ = k • period o`,
with the same clocks and centers (rows moved by `s c`), in the translated environment. Hence a
relative code is eligible at the shifted world exactly when it is eligible for the shifted
class (crossings translate with their walks, and the crossing constraints only see the world
coordinates, which move by a constant), and its crossing-dependent cost (`reducedCost`: two raw
wall arms and the signed lattice walk) is the same. The two center gauges are common to all
codes of a class, so the first minimizers coincide. This holds for every world point.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput

open Integrator Recipes

/-! ### Translation invariance of the deterministic ingredients -/

theorem walkPoint_translateRoad (R : ParametrizedWalk) (z : ℤ × ℤ) (u : ℝ) :
    walkPoint (P1.translateRoad R z) u = walkPoint R u + toPlane z := by
  simp only [walkPoint, P1.translateRoad, R418.toPlane_add]
  module

theorem costPrimitive_shift (c : Config) (R : ParametrizedWalk) (z : ℤ × ℤ) :
    Roads.costPrimitive (Shape.shift z c) (P1.translateRoad R (-z)) = Roads.costPrimitive c R := by
  unfold Roads.costPrimitive
  congr 1
  funext j
  rw [Shape.shift_apply_apply]
  congr 2
  apply Subtype.ext
  rw [Bridge.coe_edgeShift]
  simp only [P1.translateRoad, Sym2.map_mk, neg_add_cancel_right]

theorem rawOccurrenceCost_shift (h : Plane →L[ℝ] ℝ) (c : Config) (R : ParametrizedWalk)
    (z : ℤ × ℤ) (u v : ℝ) :
    P2.rawOccurrenceCost h (Shape.shift z c) (P1.translateRoad R (-z)) u v =
      P2.rawOccurrenceCost h c R u v := by
  unfold P2.rawOccurrenceCost P2.signedOccurrencePrimitive
  rw [costPrimitive_shift, walkPoint_translateRoad, walkPoint_translateRoad, map_add, map_add]
  ring

theorem edgeWeight_shift (c : Config) (z x y : ℤ × ℤ) :
    Recipes.Primary.edgeWeight (Shape.shift z c) (x + -z) (y + -z) =
      Recipes.Primary.edgeWeight c x y := by
  unfold Recipes.Primary.edgeWeight
  have hadj : grid.Adj (x + -z) (y + -z) ↔ grid.Adj x y := (Bridge.shiftIso (-z)).map_adj_iff
  by_cases hxy : grid.Adj x y
  · rw [dite_eq_left (hadj.mpr hxy), dite_eq_left hxy, Shape.shift_apply_apply]
    congr 2
    apply Subtype.ext
    rw [Bridge.coe_edgeShift]
    simp only [Sym2.map_mk, neg_add_cancel_right]
  · rw [dite_eq_right (fun h' => hxy (hadj.mp h')), dite_eq_right hxy]

theorem listCost_shift (c : Config) (z : ℤ × ℤ) : ∀ L : List (ℤ × ℤ),
    Recipes.Primary.listCost (Shape.shift z c) (L.map (· + -z)) = Recipes.Primary.listCost c L
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    have ih := listCost_shift c z (y :: rest)
    simp only [List.map_cons] at ih ⊢
    rw [Recipes.Primary.listCost, Recipes.Primary.listCost, edgeWeight_shift, ih]

theorem listSegments_map (z : ℤ × ℤ) : ∀ vs : List (ℤ × ℤ),
    listSegments (vs.map (· + z)) =
      (listSegments vs).map fun q => (q.1 + toPlane z, q.2 + toPlane z)
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    have ih := listSegments_map z (y :: rest)
    simp only [List.map_cons] at ih ⊢
    rw [listSegments, listSegments, ih, List.map_cons, R418.toPlane_add, R418.toPlane_add]

theorem exists_walk_translate (x y z : ℤ × ℤ) (vs : List (ℤ × ℤ)) :
    (∃ q : grid.Walk (x + -z) (y + -z), q.support = vs) ↔
      ∃ q : grid.Walk x y, q.support = vs.map (· + z) := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(q.map (Bridge.shiftIso z).toHom).copy
      ((Bridge.shiftIso_apply z (x + -z)).trans (neg_add_cancel_right x z))
      ((Bridge.shiftIso_apply z (y + -z)).trans (neg_add_cancel_right y z)), ?_⟩
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, hq]
    rfl
  · rintro ⟨q, hq⟩
    refine ⟨(q.map (Bridge.shiftIso (-z)).toHom).copy (Bridge.shiftIso_apply (-z) x)
      (Bridge.shiftIso_apply (-z) y), ?_⟩
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, hq, List.map_map]
    conv_rhs => rw [← List.map_id vs]
    congr 1
    funext v
    simp [Bridge.shiftIso_apply]

theorem joined_add (t : Plane) : ∀ (x y : Plane) (L : List (Plane × Plane)),
    Recipes.Integrator.LinkCoding.Joined (x + t) (y + t) (L.map fun q => (q.1 + t, q.2 + t)) ↔
      Recipes.Integrator.LinkCoding.Joined x y L
  | x, y, [] => by simp only [List.map_nil, Recipes.Integrator.LinkCoding.Joined, add_left_inj]
  | x, y, q :: L => by
    simp only [List.map_cons, Recipes.Integrator.LinkCoding.Joined, add_left_inj]
    rw [joined_add t q.2 y L]

theorem segmentPoint_add (q : Plane × Plane) (t : Plane) (θ : unitInterval) :
    Links.segmentPoint (q.1 + t, q.2 + t) θ = Links.segmentPoint q θ + t := by
  simp only [Links.segmentPoint]
  module

theorem ofFn_shift {n : ℕ} (F : Fin n → Plane × Plane) (t : Plane) :
    List.ofFn (fun i => ((F i).1 + t, (F i).2 + t)) =
      (List.ofFn F).map fun q => (q.1 + t, q.2 + t) := by
  rw [List.map_ofFn]
  rfl

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem admissibleState_cast (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) {n n' : ℕ}
    (h : n' = n) (cd : ℝ × ℝ) (e : Plane × Plane) (F : Fin n → Plane × Plane) :
    Recipes.Integrator.LinkCoding.AdmissibleState I w j row (cd, e, fun i : Fin n' => F (Fin.cast h i)) ↔
      Recipes.Integrator.LinkCoding.AdmissibleState I w j row (cd, e, F) := by
  subst h
  rfl

theorem firstMinimum_congr {ι : Type*} [Encodable ι] {e e' : ι → Prop} {c c' : ι → ℝ}
    (he : ∀ i, e i ↔ e' i) (C : ℝ) (hc : ∀ i, e i → c i = c' i + C) :
    Recipes.Output.firstMinimum e c = Recipes.Output.firstMinimum e' c' := by
  have key : ∀ i, Recipes.Output.firstMinimum e c = some i ↔
      Recipes.Output.firstMinimum e' c' = some i := by
    intro i
    rw [firstMinimum_eq_some_iff, firstMinimum_eq_some_iff]
    constructor
    · rintro ⟨hi, hmin, hfirst⟩
      refine ⟨(he i).mp hi, fun j hj => ?_, fun j hj hcj => ?_⟩
      · have h := hmin j ((he j).mpr hj)
        rw [hc i hi, hc j ((he j).mpr hj)] at h
        linarith
      · exact hfirst j ((he j).mpr hj) (by rw [hc j ((he j).mpr hj), hc i hi, hcj])
    · rintro ⟨hi, hmin, hfirst⟩
      have hi' := (he i).mpr hi
      refine ⟨hi', fun j hj => ?_, fun j hj hcj => ?_⟩
      · have h := hmin j ((he j).mp hj)
        rw [hc i hi', hc j hj]
        linarith
      · rw [hc j hj, hc i hi'] at hcj
        exact hfirst j ((he j).mp hj) (by linarith)
  cases h : Recipes.Output.firstMinimum e c with
  | none =>
    cases h' : Recipes.Output.firstMinimum e' c' with
    | none => rfl
    | some i => exact absurd ((key i).mpr h') (by rw [h]; exact (Option.some_ne_none i).symm)
  | some i => exact ((key i).mp h).symm

/-! ### The crossing constraints under the shift -/

section Constraints

variable (I : Run P p S) (o : Fin 2) (k c : ℤ) {w : WorldKey}
  (ho : Gauges.orientation w = o) (ho' : Gauges.orientation (keyShift I o k w) = o)
  (horigin : Gauges.origin (keyShift I o k w) = Gauges.origin w + (k - c) • I.periods o)
include ho ho' horigin

theorem admissibleState_shift (J : ℤ) (row : ℝ) {n : ℕ} (cd : ℝ × ℝ) (x y : Plane)
    (F : Fin n → Plane × Plane) :
    Recipes.Integrator.LinkCoding.AdmissibleState I (keyShift I o k w) (J + k) (row + (I.plan.g.s : ℝ) * c)
        (cd, (x + toPlane (k • I.periods o), y + toPlane (k • I.periods o)),
          fun i => ((F i).1 + toPlane (k • I.periods o), (F i).2 + toPlane (k • I.periods o))) ↔
      Recipes.Integrator.LinkCoding.AdmissibleState I w J row (cd, (x, y), F) := by
  set t := toPlane (k • I.periods o) with ht
  have hcs (z : Plane) := coordinates_shift I o k c ho ho' horigin z
  have hcol := columnCoordinate_shift I o k c ho ho' horigin J
  have hband (z : Plane) :
      |(Links.coordinates I (keyShift I o k w) (z + t)).2 - (row + (I.plan.g.s : ℝ) * c)| ≤
          (I.plan.g.s : ℝ) / 50 ↔
        |(Links.coordinates I w z).2 - row| ≤ (I.plan.g.s : ℝ) / 50 := by
    rw [hcs, Prod.snd_add, add_sub_add_right_eq_sub]
  have hstrip (z : Plane) :
      (Links.columnCoordinate I (keyShift I o k w) (J + k) * (1 - (I.plan.g.s : ℝ)^2) -
            (I.plan.g.s : ℝ) / 20 ≤ (Links.coordinates I (keyShift I o k w) (z + t)).1 ∧
          (Links.coordinates I (keyShift I o k w) (z + t)).1 ≤
            (Links.columnCoordinate I (keyShift I o k w) (J + k) + 1) *
              (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20) ↔
        (Links.columnCoordinate I w J * (1 - (I.plan.g.s : ℝ)^2) - (I.plan.g.s : ℝ) / 20 ≤
            (Links.coordinates I w z).1 ∧
          (Links.coordinates I w z).1 ≤ (Links.columnCoordinate I w J + 1) *
            (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20) := by
    rw [hcs, hcol, Prod.fst_add]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith
  have hdraw (z z' : Plane) :
      (Links.coordinates I (keyShift I o k w) (z + t)).1 - (I.plan.g.s : ℝ) / 20 ≤
          (Links.coordinates I (keyShift I o k w) (z' + t)).1 ↔
        (Links.coordinates I w z).1 - (I.plan.g.s : ℝ) / 20 ≤ (Links.coordinates I w z').1 := by
    rw [hcs, hcs, Prod.fst_add, Prod.fst_add]
    constructor <;> intro h <;> linarith
  have hsp (q : Plane × Plane) (θ : unitInterval) :
      Links.segmentPoint (q.1 + t, q.2 + t) θ = Links.segmentPoint q θ + t :=
    segmentPoint_add q t θ
  unfold Recipes.Integrator.LinkCoding.AdmissibleState Recipes.Integrator.LinkCoding.stateSegments
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton, ofFn_shift, joined_add, hsp,
    hband, hstrip, hdraw]

end Constraints

/-! ### Eligibility, costs and the selected code under the slot shift -/

section Selection

variable (I : Run P p S) (o : Fin 2) (k c : ℤ) {w : WorldKey}
  (ho : Gauges.orientation w = o) (ho' : Gauges.orientation (keyShift I o k w) = o)
  (horigin : Gauges.origin (keyShift I o k w) = Gauges.origin w + (k - c) • I.periods o)
  (hkind : (keyShift I o k w).1 = w.1)
include ho ho' horigin hkind

theorem vertexCrossing_slotShift (J : ℤ) (row : ℝ) (ω : I.Ω) (a b : ℤ) (vs : List (ℤ × ℤ)) :
    Closure.Output.VertexCrossing I w J row (Recipes.Output.slotShift I o k ω) a b vs ↔
      Closure.Output.VertexCrossing I (keyShift I o k w) (J + k)
        (row + (I.plan.g.s : ℝ) * c) ω a b (vs.map (· + k • I.periods o)) := by
  have hW := wall_slotShift I o k c ho ho' horigin hkind J ω
  have hW' := wall_succ_slotShift I o k c ho ho' horigin hkind J ω
  have hC := center_slotShift I o k c ho ho' horigin hkind J row ω
  have hC' := center_succ_slotShift I o k c ho ho' horigin hkind J row ω
  rw [vertexCrossing_iff, vertexCrossing_iff]
  apply and_congr
  · rw [hW, hW']
    exact exists_walk_translate _ _ _ vs
  · have hlen : (listSegments (vs.map (· + k • I.periods o))).length =
        (listSegments vs).length := by
      rw [listSegments_map, List.length_map]
    have hstate : vertexState I (keyShift I o k w) (J + k) (row + (I.plan.g.s : ℝ) * c) ω a b
        (vs.map (· + k • I.periods o)) =
        (((Links.wall I w J (Recipes.Output.slotShift I o k ω)).1.2 a -
            (Links.wall I w J (Recipes.Output.slotShift I o k ω)).1.2
              (Links.center I w J row (Recipes.Output.slotShift I o k ω)),
          (Links.wall I w (J + 1) (Recipes.Output.slotShift I o k ω)).1.2 b -
            (Links.wall I w (J + 1) (Recipes.Output.slotShift I o k ω)).1.2
              (Links.center I w (J + 1) row (Recipes.Output.slotShift I o k ω))),
          (walkPoint (Links.wall I w J (Recipes.Output.slotShift I o k ω)) a +
              toPlane (k • I.periods o),
            walkPoint (Links.wall I w (J + 1) (Recipes.Output.slotShift I o k ω)) b +
              toPlane (k • I.periods o)),
          fun i => (((listSegments vs).get (Fin.cast hlen i)).1 + toPlane (k • I.periods o),
            ((listSegments vs).get (Fin.cast hlen i)).2 + toPlane (k • I.periods o))) := by
      rw [hW, hW', hC, hC', walkPoint_translateRoad, walkPoint_translateRoad, R418.toPlane_neg,
        neg_add_cancel_right, neg_add_cancel_right]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext i
      change (listSegments (vs.map (· + k • I.periods o))).get i = _
      simp only [List.get_eq_getElem, listSegments_map, List.getElem_map, Fin.val_cast]
    rw [hstate, admissibleState_cast I _ _ _ hlen _ _
      (fun j => (((listSegments vs).get j).1 + toPlane (k • I.periods o),
        ((listSegments vs).get j).2 + toPlane (k • I.periods o))),
      admissibleState_shift I o k c ho ho' horigin J row]
    rfl

theorem leftBase_slotShift (J : ℤ) (row : ℝ) (ω : I.Ω) :
    Closure.Output.leftBase I w J row (Recipes.Output.slotShift I o k ω) =
      Closure.Output.leftBase I (keyShift I o k w) (J + k) (row + (I.plan.g.s : ℝ) * c) ω := by
  unfold Closure.Output.leftBase
  rw [center_slotShift I o k c ho ho' horigin hkind]

theorem rightBase_slotShift (J : ℤ) (row : ℝ) (ω : I.Ω) :
    Closure.Output.rightBase I w J row (Recipes.Output.slotShift I o k ω) =
      Closure.Output.rightBase I (keyShift I o k w) (J + k) (row + (I.plan.g.s : ℝ) * c) ω := by
  unfold Closure.Output.rightBase
  rw [center_succ_slotShift I o k c ho ho' horigin hkind]

theorem baseVertex_slotShift (J : ℤ) (row : ℝ) (ω : I.Ω) :
    Closure.Output.baseVertex I w J row (Recipes.Output.slotShift I o k ω) =
      Closure.Output.baseVertex I (keyShift I o k w) (J + k) (row + (I.plan.g.s : ℝ) * c) ω +
        -(k • I.periods o) := by
  unfold Closure.Output.baseVertex
  rw [wall_slotShift I o k c ho ho' horigin hkind, leftBase_slotShift I o k c ho ho' horigin hkind]
  rfl

theorem absCode_slotShift (J : ℤ) (row : ℝ) (ω : I.Ω) (κ : Closure.Output.RelCode) :
    Closure.Output.absCode I w J row (Recipes.Output.slotShift I o k ω) κ =
      ((Closure.Output.absCode I (keyShift I o k w) (J + k) (row + (I.plan.g.s : ℝ) * c) ω κ).1,
        (Closure.Output.absCode I (keyShift I o k w) (J + k) (row + (I.plan.g.s : ℝ) * c) ω κ).2.1,
        (Closure.Output.absCode I (keyShift I o k w) (J + k)
          (row + (I.plan.g.s : ℝ) * c) ω κ).2.2.map (· + -(k • I.periods o))) := by
  unfold Closure.Output.absCode
  rw [leftBase_slotShift I o k c ho ho' horigin hkind, rightBase_slotShift I o k c ho ho' horigin hkind,
    baseVertex_slotShift I o k c ho ho' horigin hkind, List.map_map]
  congr 3
  funext v
  simp only [Function.comp_apply]
  abel

theorem vertexEligible_slotShift (J : ℤ) (row : ℝ) (ω : I.Ω) (κ : Closure.Output.RelCode) :
    Closure.Output.VertexEligible I w J row (Recipes.Output.slotShift I o k ω) κ ↔
      Closure.Output.VertexEligible I (keyShift I o k w) (J + k)
        (row + (I.plan.g.s : ℝ) * c) ω κ := by
  unfold Closure.Output.VertexEligible
  rw [absCode_slotShift I o k c ho ho' horigin hkind,
    vertexCrossing_slotShift I o k c ho ho' horigin hkind, List.map_map]
  simp only
  congr! 1
  conv_rhs => rw [← List.map_id (Closure.Output.absCode I (keyShift I o k w) (J + k)
    (row + (I.plan.g.s : ℝ) * c) ω κ).2.2]
  congr 1
  funext v
  simp

theorem reducedCost_slotShift (J : ℤ) (row : ℝ) (ω : I.Ω) (κ : Closure.Output.RelCode) :
    reducedCost I w J row (Recipes.Output.slotShift I o k ω) κ =
      reducedCost I (keyShift I o k w) (J + k) (row + (I.plan.g.s : ℝ) * c) ω κ := by
  unfold reducedCost
  rw [absCode_slotShift I o k c ho ho' horigin hkind,
    environment_gauges_slotShift I o k c ho ho' horigin hkind,
    wall_slotShift I o k c ho ho' horigin hkind, wall_succ_slotShift I o k c ho ho' horigin hkind,
    center_slotShift I o k c ho ho' horigin hkind, center_succ_slotShift I o k c ho ho' horigin hkind,
    rawOccurrenceCost_shift, rawOccurrenceCost_shift, listCost_shift,
    walkPoint_translateRoad, walkPoint_translateRoad, add_sub_add_right_eq_sub]

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The selected code is covariant under the slot shift.** -/
theorem selectedCode_slotShift (J : ℤ) (row : ℝ) (ω : I.Ω) :
    Closure.Output.selectedCode hPF hp hMoment hμ I w J row (Recipes.Output.slotShift I o k ω) =
      Closure.Output.selectedCode hPF hp hMoment hμ I (keyShift I o k w) (J + k)
        (row + (I.plan.g.s : ℝ) * c) ω := by
  unfold Closure.Output.selectedCode
  refine firstMinimum_congr (vertexEligible_slotShift I o k c ho ho' horigin hkind J row ω)
    (centerGauges hPF hp hMoment hμ I w J row (Recipes.Output.slotShift I o k ω) -
      centerGauges hPF hp hMoment hμ I (keyShift I o k w) (J + k) (row + (I.plan.g.s : ℝ) * c) ω)
    fun κ hκ => ?_
  rw [vertexCost_eq hPF hp hMoment hμ I w J row _ κ hκ,
    vertexCost_eq hPF hp hMoment hμ I _ _ _ ω κ
      ((vertexEligible_slotShift I o k c ho ho' horigin hkind J row ω κ).mp hκ),
    reducedCost_slotShift I o k c ho ho' horigin hkind]
  ring

end Gauged

end Selection

/-! ### U3 -/

section U3

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **U3, proved (for every world point).** -/
theorem selectedCode_covariant (I : Run P p S) (o : Fin 2) (k : ℤ) :
    ∀ᵐ ω ∂I.Q F,
      (∀ i : ℤ, Closure.Output.selectedCode hPF hp hMoment hμ I (Closure.Improvement.primaryKey o) i
          (Recipes.Primary.primaryRow I i) (Recipes.Output.slotShift I o k ω) =
        Closure.Output.selectedCode hPF hp hMoment hμ I (Closure.Improvement.primaryKey o) (i + k)
          (Recipes.Primary.primaryRow I (i + k)) ω) ∧
      ∀ (side : Fin 2) (i J : ℤ) (y : ℝ),
        Closure.Output.selectedCode hPF hp hMoment hμ I
            (Closure.Improvement.transitionKey I o side i) J y
            (Recipes.Output.slotShift I o k ω) =
          Closure.Output.selectedCode hPF hp hMoment hμ I
            (Closure.Improvement.transitionKey I o side (i + k)) (J + k) y ω := by
  refine Filter.Eventually.of_forall fun ω => ⟨fun i => ?_, fun side i J y => ?_⟩
  · have hkey : keyShift I o k (Closure.Improvement.primaryKey o) =
        Closure.Improvement.primaryKey o :=
      Recipes.Output.transitionKeyShift_global WorldKind.primary (by decide) o 0 _
    have ho : Gauges.orientation (Closure.Improvement.primaryKey o) = o :=
      Gauges.orientation_worldKey _ _ _
    have h := selectedCode_slotShift I o k k ho (by rw [hkey]; exact ho)
      (by rw [hkey, sub_self, zero_smul, add_zero]) (by rw [hkey]) hPF hp hMoment hμ i
      (Recipes.Primary.primaryRow I i) ω
    rw [h, hkey]
    congr 1
    unfold Recipes.Primary.primaryRow Recipes.Primary.slope
    push_cast
    ring
  · have hkey : keyShift I o k (Closure.Improvement.transitionKey I o side i) =
        Closure.Improvement.transitionKey I o side (i + k) :=
      Recipes.Output.transitionKeyShift_transitionWorld I o side i k
    have ho : Gauges.orientation (Closure.Improvement.transitionKey I o side i) = o :=
      Gauges.orientation_worldKey _ _ _
    have ho' : Gauges.orientation (Closure.Improvement.transitionKey I o side (i + k)) = o :=
      Gauges.orientation_worldKey _ _ _
    have horigin : Gauges.origin (Closure.Improvement.transitionKey I o side (i + k)) =
        Gauges.origin (Closure.Improvement.transitionKey I o side i) + (k - 0) • I.periods o := by
      unfold Closure.Improvement.transitionKey Gauges.transitionWorld
      rw [Gauges.origin_worldKey, Gauges.origin_worldKey, sub_zero, add_zsmul]
    have h := selectedCode_slotShift I o k 0 ho (by rw [hkey]; exact ho') (by rw [hkey]; exact horigin)
      (by rw [hkey]; rfl) hPF hp hMoment hμ J y ω
    rw [h, hkey]
    congr 1
    push_cast
    ring

end U3

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput
