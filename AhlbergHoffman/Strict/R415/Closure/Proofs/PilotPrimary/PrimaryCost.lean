/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.Carrier
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Crossings
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.SelectedCode
import AhlbergHoffman.R418.Basic.Plane
import Mathlib.Tactic

/-! # The primary piece costs `Z`

On the tracking event of the common baseline and of every primary wall (`Tracking.lean`) every
canonical cut is a window meeting (`PrimaryMeetings`) and its vertex lies in its slot region. The
selected vertex-ended link (it exists and costs the infimum) attaches forward at both walls:
its wall clocks lie within `s/25` of the centers at the midpoint row, the cut clocks within
`(1+s)8r` of the cut heights (`forward_wall_order`). The attached crossing then costs the link
plus the two residual arms (`totalPrimaryCrossing_cost`) and the baseline piece costs
`B_i β`. Every point of both candidates lies in the slot box at network height at most `3s`, so
their edges pass the slot edge test and are retained in the primary world, where the environment
is the original one. The tie rule gives `min(B_i, X_i/β + E_i)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Mesh coordinates of the primary world -/

theorem abFrame_orientation (I : Run P p S) (o : Fin 2) (v : Plane) :
    abFrame I.plan.g v o = (I.plan.g.frame v o -
        (I.plan.g.s : ℝ) * I.plan.g.frame v (Gauges.transverse o)) / (1 - (I.plan.g.s : ℝ) ^ 2) ∧
      abFrame I.plan.g v (Gauges.transverse o) = (I.plan.g.frame v (Gauges.transverse o) -
        (I.plan.g.s : ℝ) * I.plan.g.frame v o) / (1 - (I.plan.g.s : ℝ) ^ 2) := by
  fin_cases o
  · exact ⟨abFrame_zero I.plan.g v, abFrame_one I.plan.g v⟩
  · exact ⟨abFrame_one I.plan.g v, abFrame_zero I.plan.g v⟩

/-- The mesh coordinates of the primary world of direction `o` are the scaled network
coordinates of that direction. -/
theorem meshPoint_primaryKey (I : Run P p S) (o : Fin 2) (x : Plane) :
    (Gauges.meshPoint I (primaryKey o) x).1 =
        networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • x) 0 ∧
      (Gauges.meshPoint I (primaryKey o) x).2 =
        networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • x) 1 := by
  have hs := Recipes.Primary.geometry_s I o
  obtain ⟨h0, h1⟩ := geometry_frame_apply I o ((1 / (I.n : ℝ)) • x)
  obtain ⟨ha, hb⟩ := abFrame_orientation I o ((1 / (I.n : ℝ)) • x)
  have hA := abFrame_zero (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • x)
  have hB := abFrame_one (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • x)
  have hm1 : (Gauges.meshPoint I (primaryKey o) x).1 = abFrame I.plan.g ((1 / (I.n : ℝ)) • x) o := by
    simp only [Gauges.meshPoint, primaryKey, Gauges.origin_worldKey, Gauges.orientation_worldKey,
      R418.toPlane_zero', sub_zero]
  have hm2 : (Gauges.meshPoint I (primaryKey o) x).2 =
      abFrame I.plan.g ((1 / (I.n : ℝ)) • x) (Gauges.transverse o) := by
    simp only [Gauges.meshPoint, primaryKey, Gauges.origin_worldKey, Gauges.orientation_worldKey,
      R418.toPlane_zero', sub_zero]
  refine ⟨?_, ?_⟩
  · rw [hm1]
    change _ = abFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • x) 0
    rw [ha, hA, ← h0, ← h1, hs]
  · rw [hm2]
    change _ = abFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • x) 1
    rw [hb, hB, ← h0, ← h1, hs]

/-! ### Points of finite walks -/

theorem finiteWalkPoint_zero {x y : ℤ × ℤ} (q : grid.Walk x y) (k : Fin q.length) :
    finiteWalkPoint q k 0 = toPlane (q.getVert k) := by
  simp [finiteWalkPoint]

theorem finiteWalkPoint_one {x y : ℤ × ℤ} (q : grid.Walk x y) (k : Fin q.length) :
    finiteWalkPoint q k 1 = toPlane (q.getVert ((k : ℕ) + 1)) := by
  simp [finiteWalkPoint]

/-- A condition at both endpoints of every edge, from a condition at every point of the walk. -/
theorem walk_edges_of_points {x y : ℤ × ℤ} (q : grid.Walk x y) (T : Set Edge) (V : Plane → Prop)
    (hT : ∀ (u v : ℤ × ℤ) (huv : grid.Adj u v), V (toPlane u) → V (toPlane v) →
      (⟨s(u, v), huv⟩ : Edge) ∈ T)
    (hq : ∀ (k : Fin q.length) (θ : unitInterval), V (finiteWalkPoint q k θ)) :
    ∀ d ∈ q.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ T := by
  intro d hd
  obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hd
  have hi : i < q.length := by simpa only [SimpleGraph.Walk.length_darts] using hi'
  rw [SimpleGraph.Walk.darts_getElem_eq_getVert i hi']
  have h0 := hq ⟨i, hi⟩ 0
  have h1 := hq ⟨i, hi⟩ 1
  rw [finiteWalkPoint_zero] at h0
  rw [finiteWalkPoint_one] at h1
  exact hT _ _ (q.adj_getVert_succ hi) h0 h1

/-- The points of a vertex-ended crossing are the points of its lattice walk. -/
theorem crossing_point (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c : Links.Crossing I w j row ω) {x y : ℤ × ℤ} (q : grid.Walk x y)
    (hseg : Links.segments c.path = Closure.Output.walkSegments q) (k : Fin q.length)
    (θ : unitInterval) :
    ∃ k' : Fin (Links.segments c.path).length,
      Links.segmentPoint ((Links.segments c.path).get k') θ = finiteWalkPoint q k θ := by
  have hlen : (k : ℕ) < (Links.segments c.path).length := by
    rw [hseg, Closure.Output.walkSegments, List.length_map, SimpleGraph.Walk.length_darts]
    exact k.2
  refine ⟨⟨k, hlen⟩, ?_⟩
  have key : ∀ (l : List (Plane × Plane)) (hl : l = Closure.Output.walkSegments q)
      (h : (k : ℕ) < l.length),
      l.get ⟨k, h⟩ = (toPlane (q.getVert k), toPlane (q.getVert ((k : ℕ) + 1))) := by
    intro l hl h
    subst hl
    have hk : (k : ℕ) < q.darts.length := by
      rw [SimpleGraph.Walk.length_darts]
      exact k.2
    simp only [List.get_eq_getElem, Closure.Output.walkSegments, List.getElem_map]
    rw [SimpleGraph.Walk.darts_getElem_eq_getVert _ hk]
  rw [key _ hseg hlen]
  rfl

theorem darts_copy_forall {x y x' y' : ℤ × ℤ} (q : grid.Walk x y) (hx : x = x') (hy : y = y')
    (Pd : grid.Dart → Prop) (h : ∀ d ∈ q.darts, Pd d) : ∀ d ∈ (q.copy hx hy).darts, Pd d := by
  subst hx hy
  exact h

theorem darts_append_forall {x y z : ℤ × ℤ} (q₀ : grid.Walk x y) (q₁ : grid.Walk y z)
    (Pd : grid.Dart → Prop) (h₀ : ∀ d ∈ q₀.darts, Pd d) (h₁ : ∀ d ∈ q₁.darts, Pd d) :
    ∀ d ∈ (q₀.append q₁).darts, Pd d := by
  intro d hd
  rw [SimpleGraph.Walk.darts_append, List.mem_append] at hd
  rcases hd with hd | hd
  · exact h₀ d hd
  · exact h₁ d hd

/-! ### The slot box and the primary band -/

/-- A point of the slot box of slot `i` at network height at most `3s` (scaled coordinates of
direction `o`). -/
def SlotPoint (I : Run P p S) (o : Fin 2) (i : ℤ) (X : Plane) : Prop :=
  -3 * (I.plan.g.s : ℝ) ≤ networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • X) 1 ∧
    networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • X) 1 ≤ 3 * (I.plan.g.s : ℝ) ∧
    (i : ℝ) - 1 ≤ networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • X) 0 ∧
    networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • X) 0 ≤ (i : ℝ) + 2

theorem retained_of_height (I : Run P p S) (o : Fin 2) (u v : ℤ × ℤ) (huv : grid.Adj u v)
    (hu : -3 * (I.plan.g.s : ℝ) ≤
        networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • toPlane u) 1 ∧
      networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • toPlane u) 1 ≤
        3 * (I.plan.g.s : ℝ))
    (hv : -3 * (I.plan.g.s : ℝ) ≤
        networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • toPlane v) 1 ∧
      networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • toPlane v) 1 ≤
        3 * (I.plan.g.s : ℝ)) :
    (⟨s(u, v), huv⟩ : Edge) ∈ Gauges.retained I (primaryKey o) := by
  have hr (x : Plane)
      (hx : -3 * (I.plan.g.s : ℝ) ≤
          networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • x) 1 ∧
        networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • x) 1 ≤
          3 * (I.plan.g.s : ℝ)) :
      x ∈ Gauges.retainedRegion I (primaryKey o) := by
    apply retainedRegion_primary I o 0 x
    change |(Gauges.meshPoint I (primaryKey o) x).2| ≤ _
    rw [(meshPoint_primaryKey I o x).2, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  exact mem_retained_of I _ _ rfl (hr _ hu) (hr _ hv)

/-- A walk whose points all lie in the slot box at height `≤ 3s` passes the slot edge test and
is retained in the primary world. -/
theorem walk_slot_edges (I : Run P p S) (o : Fin 2) (i : ℤ) {x y : ℤ × ℤ} (q : grid.Walk x y)
    (hq : ∀ (k : Fin q.length) (θ : unitInterval), SlotPoint I o i (finiteWalkPoint q k θ)) :
    ∀ d ∈ q.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o i ∧
      (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Gauges.retained I (primaryKey o) := by
  intro d hd
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact walk_edges_retainedBand q
      (frameCoordinate (networkFrame (Recipes.Primary.geometry I o)) 1) (I.n : ℝ)
      (-3 * (I.plan.g.s : ℝ)) (3 * (I.plan.g.s : ℝ)) (fun k θ => ⟨(hq k θ).1, (hq k θ).2.1⟩) d hd
  · exact walk_edges_retainedBand q
      (frameCoordinate (networkFrame (Recipes.Primary.geometry I o)) 0) (I.n : ℝ)
      ((i : ℝ) - 1) ((i : ℝ) + 2) (fun k θ => ⟨(hq k θ).2.2.1, (hq k θ).2.2.2⟩) d hd
  · exact walk_edges_of_points q _ (fun X => -3 * (I.plan.g.s : ℝ) ≤
        networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • X) 1 ∧
      networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • X) 1 ≤ 3 * (I.plan.g.s : ℝ))
      (fun u v huv hu hv => retained_of_height I o u v huv hu hv)
      (fun k θ => ⟨(hq k θ).1, (hq k θ).2.1⟩) d hd

/-- The same for a forward portion of a road whose trace over the portion lies in the box. -/
theorem portion_slot_edges (I : Run P p S) (o : Fin 2) (i : ℤ) (R : ParametrizedWalk) (a b : ℤ)
    (hab : a ≤ b) (hR : ∀ u : ℝ, (a : ℝ) ≤ u → u ≤ b → SlotPoint I o i (walkPoint R u)) :
    ∀ d ∈ (forwardPortion R a b hab).darts,
      (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o i ∧
        (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Gauges.retained I (primaryKey o) := by
  rw [forwardPortion, SimpleGraph.Walk.darts_copy]
  apply walk_slot_edges
  intro k θ
  rw [finiteWalkPoint_occurrenceWalk]
  apply hR
  · have hk : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    linarith only [hk, θ.2.1]
  · have hk : (k : ℕ) + 1 ≤ (b - a).toNat := by
      simpa only [P1.occurrenceWalk_length] using Nat.succ_le_of_lt k.2
    have hk' : (k : ℝ) + 1 ≤ ((b - a).toNat : ℝ) := by exact_mod_cast hk
    have hm : ((b - a).toNat : ℝ) = (b : ℝ) - a := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hab)
    linarith only [hk', hm, θ.2.2]

/-- Points of the tracked baseline with clock in `[i - 8r, i + 1 + 8r]` lie in the box. -/
theorem baseline_slotPoint (I : Run P p S) (o : Fin 2) (R : ParametrizedWalk)
    (hR : ∀ u, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint R u -
      R.1.2 u • Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (i : ℤ) (u : ℝ) (hlo : (i : ℝ) - 8 * (Recipes.Primary.slope I / 1000) ≤ R.1.2 u)
    (hhi : R.1.2 u ≤ (i : ℝ) + 1 + 8 * (Recipes.Primary.slope I / 1000)) :
    SlotPoint I o i (walkPoint R u) := by
  have hs := slope_pos I
  have hs1 := slope_lt I
  have h := network_tracking_coordinates (Recipes.Primary.geometry I o) R (I.n : ℝ) _ hR u
  have h0 := abs_le.mp h.1
  have h1 := abs_le.mp h.2
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  rw [hsl] at hlo hhi h0 h1
  unfold SlotPoint
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Points of a tracked wall `j ∈ {i, i+1}` whose height above the baseline lies in
`[-3s, 3s]` up to the tracking error lie in the box. -/
theorem wall_slotPoint (I : Run P p S) (o : Fin 2) (i j : ℤ) (hj : i ≤ j ∧ j ≤ i + 1)
    (W : ParametrizedWalk) (θ : ℝ)
    (hW : ∀ u, |slopedFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • walkPoint W u) 0 -
        j| ≤ 4 * (Recipes.Primary.slope I / 1000) ∧
      |slopedFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • walkPoint W u) 1 -
        (θ + W.1.2 u)| ≤ 4 * (Recipes.Primary.slope I / 1000))
    (u : ℝ)
    (hlo : -3 * (I.plan.g.s : ℝ) + (1 + (I.plan.g.s : ℝ)) * (4 * ((I.plan.g.s : ℝ) / 1000)) ≤
      θ + W.1.2 u - (I.plan.g.s : ℝ) * j)
    (hhi : θ + W.1.2 u - (I.plan.g.s : ℝ) * j ≤
      3 * (I.plan.g.s : ℝ) - (1 + (I.plan.g.s : ℝ)) * (4 * ((I.plan.g.s : ℝ) / 1000))) :
    SlotPoint I o i (walkPoint W u) := by
  have hs := slope_pos I
  have hs1 := slope_lt I
  have hgs : ((Recipes.Primary.geometry I o).s : ℝ) = (I.plan.g.s : ℝ) :=
    Recipes.Primary.geometry_s_real I o
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have ht := vertical_tracking_transverse W (slopedFrame (Recipes.Primary.geometry I o))
    (I.n : ℝ) ((Recipes.Primary.geometry I o).s : ℝ) j θ _ hW u
  rw [slopedFrame_transverse, hgs, abs_of_pos hs, hsl] at ht
  have h0 := abs_le.mp (hW u).1
  rw [hsl] at h0
  have hx : networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • walkPoint W u) 0 =
      slopedFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • walkPoint W u) 0 := by
    simp only [slopedFrame, ContinuousLinearEquiv.trans_apply, slopedCoordinates_zero]
  have hji : (i : ℝ) ≤ j := by exact_mod_cast hj.1
  have hjj : (j : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hj.2
  have ht' := abs_le.mp ht
  unfold SlotPoint
  rw [hx]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Points of a midpoint-row crossing of slot `i` (band `s/50`, strip margin `s/20` in link
coordinates) lie in the box. -/
theorem link_slotPoint (I : Run P p S) (o : Fin 2) (i : ℤ) (X : Plane)
    (hband : |(Links.coordinates I (primaryKey o) X).2 - Recipes.Primary.primaryRow I i| ≤
      (I.plan.g.s : ℝ) / 50)
    (hstrip : (i : ℝ) * (1 - (I.plan.g.s : ℝ) ^ 2) - (I.plan.g.s : ℝ) / 20 ≤
        (Links.coordinates I (primaryKey o) X).1 ∧
      (Links.coordinates I (primaryKey o) X).1 ≤
        ((i : ℝ) + 1) * (1 - (I.plan.g.s : ℝ) ^ 2) + (I.plan.g.s : ℝ) / 20) :
    SlotPoint I o i X := by
  have hs := slope_pos I
  have hs1 := slope_lt I
  have hc := Links.coordinates_eq_meshPoint I (primaryKey o) X
  obtain ⟨hm1, hm2⟩ := meshPoint_primaryKey I o X
  rw [hc] at hband hstrip
  dsimp only at hband hstrip
  rw [hm1, hm2] at hband
  rw [hm1] at hstrip
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  unfold Recipes.Primary.primaryRow at hband
  rw [hsl] at hband
  have hb := abs_le.mp hband
  set A := networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • X) 0 with hA
  set B := networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • X) 1 with hB
  have hD : (15 : ℝ) / 16 ≤ 1 - (I.plan.g.s : ℝ) ^ 2 := by nlinarith
  have hA1 : (i : ℝ) - 1 / 10 ≤ A := by nlinarith [hstrip.1]
  have hA2 : A ≤ (i : ℝ) + 1 + 1 / 10 := by nlinarith [hstrip.2]
  unfold SlotPoint
  refine ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩

/-! ### Small facts -/

/-- The primary link type is the primary world of its own direction. -/
theorem phasedX_primaryLink {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
    (hμ : IsShapeNorm P μ) (I : Run P p S) (hI : Closure.Improvement.Side I) (o : Fin 2) (i : ℤ)
    (ω : I.Ω) :
    phasedX hPF hp hMoment hμ I (Links.primaryLink I o) i ω =
      (phasedInfimum hPF hp hMoment hμ I (primaryKey o) i (Recipes.Primary.primaryRow I i)
        ω).toReal := by
  have ht : Links.templateOrientation I (Links.primaryLink I o) = o := by
    apply Fin.ext
    change (o.val % (I.plan.links : ℕ)) % 2 = o.val
    rw [Nat.mod_eq_of_lt (o.isLt.trans_le hI.two_links), Nat.mod_eq_of_lt o.isLt]
  unfold phasedX
  rw [ht]
  rfl

theorem correctedPathCost_siPath (h : Plane →L[ℝ] ℝ) (ω : Config) {p q : SIPath} (hpq : p = q)
    (g₀ g₁ : ℝ) :
    Deterministic.Slots.correctedPathCost h ω p.walk g₀ g₁ =
      Deterministic.Slots.correctedPathCost h ω q.walk g₀ g₁ := by
  subst hpq
  rfl

/-- Tracking of every primary wall around `j A' + θ_j B`, with the wall height `θ_j`. -/
theorem ae_primaryWall_tracking {F : Measure ℝ≥0} [IsProbabilityMeasure F] (I : Run P p S)
    (hPF : IsIIDWeights P F) (hI : Closure.Improvement.Side I) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ (j : ℤ) (u : ℝ), ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (primaryWall I o j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          wallHeight I (primaryKey o) j ω • Roads.directionB (Recipes.Primary.geometry I o) +
          (primaryWall I o j ω).1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000 := by
  have h := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  filter_upwards [ae_wall_tracking I hPF o WorldKind.primary 0 h] with ω hW j u
  have hh := wallHeight_eq I WorldKind.primary o 0 j h ω
  rw [zero_smul, Int.cast_zero, zero_mul, sub_zero] at hh
  change ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
    walkPoint (Links.wall I (Gauges.worldKey WorldKind.primary o 0) j ω) u -
      ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
        wallHeight I (Gauges.worldKey WorldKind.primary o 0) j ω •
          Roads.directionB (Recipes.Primary.geometry I o) +
        (Links.wall I (Gauges.worldKey WorldKind.primary o 0) j ω).1.2 u •
          Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤ _
  rw [hh]
  exact hW j u

/-! ### The two candidates on the tracking event -/

/-- The darts of the attached branch of det8's total crossing. -/
theorem totalPrimaryCrossing_darts_forall (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk)
    (s ε δ : ℝ) (o : ℤ → ℝ) (hε : 2 * ε < 1) (i a b : ℤ) (p : SIPath)
    (h₀ : ∃ l r, P1.windowMeeting ((i : ℝ) - ε) (i + ε)
      (i * s - o i - δ) (i * s - o i + δ) (R, W i) l r)
    (h₁ : ∃ l r, P1.windowMeeting ((i + 1 : ℤ) - ε) ((i + 1 : ℤ) + ε)
      ((i + 1 : ℤ) * s - o (i + 1) - δ) ((i + 1 : ℤ) * s - o (i + 1) + δ)
      (R, W (i + 1)) l r)
    (ht : p.start = (W i).1.1 a ∧ p.finish = (W (i + 1)).1.1 b ∧
      (P1.canonicalWindowPair _ _ _ _ ⟨(R, W i), h₀⟩).2 ≤ a ∧
      b ≤ (P1.canonicalWindowPair _ _ _ _ ⟨(R, W (i + 1)), h₁⟩).2)
    (Pd : grid.Dart → Prop)
    (hw₀ : ∀ d ∈ (forwardPortion (W i) _ a ht.2.2.1).darts, Pd d)
    (hp : ∀ d ∈ p.walk.darts, Pd d)
    (hw₁ : ∀ d ∈ (forwardPortion (W (i + 1)) b _ ht.2.2.2).darts, Pd d) :
    ∀ d ∈ (totalPrimaryCrossing R W s ε δ o hε i (some ((a, b), p))).darts, Pd d := by
  have hpath : totalPrimaryCrossing R W s ε δ o hε i (some ((a, b), p)) =
      (((forwardPortion (W i) _ a ht.2.2.1).append (p.walk.copy ht.1 ht.2.1)).append
        (forwardPortion (W (i + 1)) b _ ht.2.2.2)).copy
          (primaryCut_vertex_eq_wall R (W i) i s (o i) ε δ h₀).symm
          (primaryCut_vertex_eq_wall R (W (i + 1)) (i + 1 : ℤ) s (o (i + 1)) ε δ h₁).symm := by
    unfold totalPrimaryCrossing
    exact (dite_eq_left h₀).trans ((dite_eq_left h₁).trans (dite_eq_left ht))
  rw [hpath]
  exact darts_copy_forall _ _ _ _ (darts_append_forall _ _ _
    (darts_append_forall _ _ _ hw₀ (darts_copy_forall _ _ _ _ hp)) hw₁)

/-- Every edge of the attached crossing passes the slot edge test and is retained. -/
theorem crossing_slot_edges (I : Run P p S) (o : Fin 2) (ω : I.Ω) (i a b : ℤ)
    (D : PrimaryMeetings (baselineRoad I o ω) (Closure.Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Closure.Output.offsets I o ω))
    (hWs : ∀ (j : ℤ) (u : ℝ),
      |slopedFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) •
          walkPoint (Closure.Output.walls I o ω j) u) 0 - j| ≤
          4 * (Recipes.Primary.slope I / 1000) ∧
        |slopedFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) •
          walkPoint (Closure.Output.walls I o ω j) u) 1 -
          (Closure.Output.offsets I o ω j + (Closure.Output.walls I o ω j).1.2 u)| ≤
          4 * (Recipes.Primary.slope I / 1000))
    (q : grid.Walk ((Links.wall I (primaryKey o) i ω).1.1 a)
      ((Links.wall I (primaryKey o) (i + 1) ω).1.1 b))
    (c : Links.Crossing I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω)
    (hseg : Links.segments c.path = Closure.Output.walkSegments q)
    (hlr : (D.pair i).2 ≤ a ∧ b ≤ (D.pair (i + 1)).2)
    (hau : (Closure.Output.walls I o ω i).1.2 a ≤ ((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) -
      Closure.Output.offsets I o ω i + (I.plan.g.s : ℝ) / 25)
    (hbl : ((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) - Closure.Output.offsets I o ω (i + 1) -
      (I.plan.g.s : ℝ) / 25 ≤ (Closure.Output.walls I o ω (i + 1)).1.2 b) :
    ∀ d ∈ (totalPrimaryCrossing (baselineRoad I o ω) (Closure.Output.walls I o ω)
        (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
        (Closure.Output.offsets I o ω) (Recipes.Output.two_cutRadius_lt_one I) i
        (some ((a, b), ⟨_, _, q⟩))).darts,
      (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o i ∧
        (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Gauges.retained I (primaryKey o) := by
  have hs := slope_pos I
  have hs1 := slope_lt I
  have hss : (I.plan.g.s : ℝ) ^ 2 ≤ (I.plan.g.s : ℝ) / 4 := by nlinarith
  refine totalPrimaryCrossing_darts_forall _ _ _ _ _ _ _ i a b ⟨_, _, q⟩ (D.nonempty i)
    (D.nonempty (i + 1)) ⟨rfl, rfl, hlr.1, hlr.2⟩ _ ?_ ?_ ?_
  · refine portion_slot_edges I o i _ _ _ _ (fun u hu₀ hu₁ => ?_)
    have hc0 : (i : ℝ) * (I.plan.g.s : ℝ) - Closure.Output.offsets I o ω i -
        (1 + (I.plan.g.s : ℝ)) * (8 * ((I.plan.g.s : ℝ) / 1000)) ≤
        (Closure.Output.walls I o ω i).1.2 ((D.pair i).2 : ℝ) := (D.wall_cut_bounds i).1
    have hm0 : (Closure.Output.walls I o ω i).1.2 ((D.pair i).2 : ℝ) ≤
        (Closure.Output.walls I o ω i).1.2 u := (Closure.Output.walls I o ω i).2.2.1 hu₀
    have hm1 : (Closure.Output.walls I o ω i).1.2 u ≤ (Closure.Output.walls I o ω i).1.2 a :=
      (Closure.Output.walls I o ω i).2.2.1 hu₁
    exact wall_slotPoint I o i i ⟨le_rfl, by omega⟩ _ _ (hWs i) u (by linarith) (by linarith)
  · refine walk_slot_edges I o i q (fun k θ => ?_)
    obtain ⟨k', hk'⟩ := crossing_point I _ _ _ ω c q hseg k θ
    rw [← hk']
    have hcol : Links.columnCoordinate I (primaryKey o) i = i :=
      Links.columnCoordinate_worldKey_zero I WorldKind.primary o i
    have hst := c.strip k' θ
    rw [hcol] at hst
    exact link_slotPoint I o i _ (c.band k' θ) hst
  · refine portion_slot_edges I o i _ _ _ _ (fun u hu₀ hu₁ => ?_)
    have hc1 : (Closure.Output.walls I o ω (i + 1)).1.2 ((D.pair (i + 1)).2 : ℝ) ≤
        ((i + 1 : ℤ) : ℝ) * (I.plan.g.s : ℝ) - Closure.Output.offsets I o ω (i + 1) +
        (1 + (I.plan.g.s : ℝ)) * (8 * ((I.plan.g.s : ℝ) / 1000)) :=
      (D.wall_cut_bounds (i + 1)).2
    have hm0 : (Closure.Output.walls I o ω (i + 1)).1.2 b ≤
        (Closure.Output.walls I o ω (i + 1)).1.2 u := (Closure.Output.walls I o ω (i + 1)).2.2.1 hu₀
    have hm1 : (Closure.Output.walls I o ω (i + 1)).1.2 u ≤
        (Closure.Output.walls I o ω (i + 1)).1.2 ((D.pair (i + 1)).2 : ℝ) :=
      (Closure.Output.walls I o ω (i + 1)).2.2.1 hu₁
    have hw := wall_slotPoint I o i (i + 1) ⟨by omega, le_rfl⟩ _ _ (hWs (i + 1)) u
    push_cast at hc1 hw
    exact hw (by linarith) (by linarith)

/-- Every edge of the baseline piece passes the slot edge test and is retained. -/
theorem baseline_slot_edges (I : Run P p S) (o : Fin 2) (ω : I.Ω) (i : ℤ)
    (D : PrimaryMeetings (baselineRoad I o ω) (Closure.Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Closure.Output.offsets I o ω))
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000) :
    ∀ d ∈ (Closure.Output.baselinePiece I o i ω).darts,
      (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o i ∧
        (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Gauges.retained I (primaryKey o) := by
  unfold Closure.Output.baselinePiece totalPrimaryBaseline
  apply portion_slot_edges
  intro u hu₀ hu₁
  rw [(D.totalPrimaryVertex_eq i).1] at hu₀
  rw [(D.totalPrimaryVertex_eq (i + 1)).1] at hu₁
  have h0 : (i : ℝ) - 8 * (Recipes.Primary.slope I / 1000) ≤
      (baselineRoad I o ω).1.2 ((D.pair i).1 : ℝ) := (D.baseline_cut_bounds i).1
  have h1 : (baselineRoad I o ω).1.2 ((D.pair (i + 1)).1 : ℝ) ≤
      ((i + 1 : ℤ) : ℝ) + 8 * (Recipes.Primary.slope I / 1000) := (D.baseline_cut_bounds (i + 1)).2
  have hm0 : (baselineRoad I o ω).1.2 ((D.pair i).1 : ℝ) ≤ (baselineRoad I o ω).1.2 u :=
    (baselineRoad I o ω).2.2.1 hu₀
  have hm1 : (baselineRoad I o ω).1.2 u ≤ (baselineRoad I o ω).1.2 ((D.pair (i + 1)).1 : ℝ) :=
    (baselineRoad I o ω).2.2.1 hu₁
  push_cast at h1
  exact baseline_slotPoint I o _ hR i u (by linarith) (by linarith)

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem cutGauge_eq_pair (I : Run P p S) (o : Fin 2) (ω : I.Ω)
    (D : PrimaryMeetings (baselineRoad I o ω) (Closure.Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Closure.Output.offsets I o ω))
    (hpair : ∀ j, cutPair I o j ω = D.pair j) (j : ℤ) :
    cutGauge hPF hp hMoment hμ I o j ω = P2.interpolatedGauge I.f.h
      (primaryEnvironment I o ω) (Closure.Output.walls I o ω j)
      (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) j ω) ((D.pair j).2 : ℝ) := by
  unfold cutGauge phasedInterpolatedGauge
  rw [hpair j]
  rfl

/-- The attached crossing costs the link plus the two residual arms. -/
theorem crossing_cost (I : Run P p S) (o : Fin 2) (ω : I.Ω) (i a b : ℤ)
    (D : PrimaryMeetings (baselineRoad I o ω) (Closure.Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Closure.Output.offsets I o ω))
    (hpair : ∀ j, cutPair I o j ω = D.pair j)
    (q : grid.Walk ((Links.wall I (primaryKey o) i ω).1.1 a)
      ((Links.wall I (primaryKey o) (i + 1) ω).1.1 b))
    (c : Links.Crossing I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω)
    (hlr : (D.pair i).2 ≤ a ∧ b ≤ (D.pair (i + 1)).2)
    (hca : c.leftOccurrence = a) (hcb : c.rightOccurrence = b)
    (hseg : Links.segments c.path = Closure.Output.walkSegments q) :
    Deterministic.Slots.correctedPathCost I.f.h (primaryEnvironment I o ω)
      (totalPrimaryCrossing (baselineRoad I o ω) (Closure.Output.walls I o ω)
        (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
        (Closure.Output.offsets I o ω) (Recipes.Output.two_cutRadius_lt_one I) i
        (some ((a, b), ⟨_, _, q⟩)))
      (cutGauge hPF hp hMoment hμ I o i ω) (cutGauge hPF hp hMoment hμ I o (i + 1) ω) =
      phasedCost hPF hp hMoment hμ I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω c +
        residualArms hPF hp hMoment hμ I o i ω := by
  have hcc : Deterministic.Slots.correctedPathCost I.f.h (primaryEnvironment I o ω)
      (totalPrimaryCrossing (baselineRoad I o ω) (Closure.Output.walls I o ω)
        (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
        (Closure.Output.offsets I o ω) (Recipes.Output.two_cutRadius_lt_one I) i
        (some ((a, b), ⟨_, _, q⟩)))
      (P2.interpolatedGauge I.f.h (primaryEnvironment I o ω) (Closure.Output.walls I o ω i)
        (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) i ω) ((D.pair i).2 : ℝ))
      (P2.interpolatedGauge I.f.h (primaryEnvironment I o ω) (Closure.Output.walls I o ω (i + 1))
        (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) (i + 1) ω)
        ((D.pair (i + 1)).2 : ℝ)) =
      vertexCenterCost I.f.h (Gauges.environment I (primaryKey o) ω)
          (Links.wall I (primaryKey o) i ω) (Links.wall I (primaryKey o) (i + 1) ω)
          (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) i ω)
          (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) (i + 1) ω)
          (Links.center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω)
          (Links.center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω) a b q +
        correctedOccurrenceCost I.f.h (Gauges.environment I (primaryKey o) ω)
          (Links.wall I (primaryKey o) i ω)
          (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) i ω) ((D.pair i).2 : ℝ)
          (Links.center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω) +
        correctedOccurrenceCost I.f.h (Gauges.environment I (primaryKey o) ω)
          (Links.wall I (primaryKey o) (i + 1) ω)
          (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) (i + 1) ω)
          (Links.center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω)
          ((D.pair (i + 1)).2 : ℝ) :=
    totalPrimaryCrossing_cost (baselineRoad I o ω) (Closure.Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Closure.Output.offsets I o ω) (Recipes.Output.two_cutRadius_lt_one I) i a b ⟨_, _, q⟩
      (D.nonempty i) (D.nonempty (i + 1)) ⟨rfl, rfl, hlr.1, hlr.2⟩ I.f.h
      (primaryEnvironment I o ω) (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) i ω)
      (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) (i + 1) ω)
      (Links.center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω)
      (Links.center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω)
  rw [cutGauge_eq_pair hPF hp hMoment hμ I o ω D hpair i,
    cutGauge_eq_pair hPF hp hMoment hμ I o ω D hpair (i + 1)]
  refine hcc.trans ?_
  simp only [vertexCenterCost, phasedCost, residualArms, phasedInterpolatedGauge,
    correctedOccurrenceCost, Deterministic.Slots.correctedPathCost]
  rw [PilotOutput.walkCost_of_segments _ c.path q hseg, hca, hcb]
  simp only [P1.walkPoint_int, primaryEnvironment, primaryWall, primaryCenter, hpair]
  ring

/-- The baseline piece costs `B_i β`. -/
theorem baseline_cost (I : Run P p S) (o : Fin 2) (ω : I.Ω) (i : ℤ)
    (D : PrimaryMeetings (baselineRoad I o ω) (Closure.Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Closure.Output.offsets I o ω))
    (hpair : ∀ j, cutPair I o j ω = D.pair j) :
    Deterministic.Slots.correctedPathCost I.f.h (primaryEnvironment I o ω)
      (Closure.Output.baselinePiece I o i ω) (cutGauge hPF hp hMoment hμ I o i ω)
      (cutGauge hPF hp hMoment hμ I o (i + 1) ω) =
      Closure.Improvement.baseline hPF hp hMoment hμ I o i ω * I.β := by
  unfold Closure.Output.baselinePiece totalPrimaryBaseline
  refine (correctedPathCost_forwardPortion _ _ _ _ _ _ _ _).trans ?_
  rw [(D.totalPrimaryVertex_eq i).1, (D.totalPrimaryVertex_eq (i + 1)).1]
  unfold Closure.Improvement.baseline baselineCost
  rw [div_mul_cancel₀ _ I.β_pos.ne', hpair i, hpair (i + 1)]

/-- **The primary piece cost at one slot**, on the tracking event of the baseline and the
walls, for a selected route `((a, b), q)` realized by a crossing `c` of cost `X_i`. -/
theorem primaryCost_of_route (I : Run P p S) (o : Fin 2) (ω : I.Ω)
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hW : ∀ (j : ℤ) (u : ℝ), ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (primaryWall I o j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          wallHeight I (primaryKey o) j ω • Roads.directionB (Recipes.Primary.geometry I o) +
          (primaryWall I o j ω).1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hcut : ∀ i, CutHit I o i ω) (i a b : ℤ)
    (q : grid.Walk ((Links.wall I (primaryKey o) i ω).1.1 a)
      ((Links.wall I (primaryKey o) (i + 1) ω).1.1 b))
    (c : Links.Crossing I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω)
    (hroute : Closure.Output.primaryRoute hPF hp hMoment hμ I o i ω = some ((a, b), ⟨_, _, q⟩))
    (hca : c.leftOccurrence = a) (hcb : c.rightOccurrence = b)
    (hseg : Links.segments c.path = Closure.Output.walkSegments q)
    (hX : phasedCost hPF hp hMoment hμ I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω c =
      phasedX hPF hp hMoment hμ I (Links.primaryLink I o) i ω) :
    (Closure.Output.pieces hPF hp hMoment hμ I o ω).primaryCost I.f.h (World.weights ω)
        (fun j => cutGauge hPF hp hMoment hμ I o j ω) I.β i =
      Closure.Output.alignedZ hPF hp hMoment hμ I o i ω := by
  have hs := slope_pos I
  have hs1 := slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hβ := I.β_pos
  have D : PrimaryMeetings (baselineRoad I o ω) (Closure.Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Closure.Output.offsets I o ω) := ⟨hcut⟩
  have hpair : ∀ j, cutPair I o j ω = D.pair j := fun j => dite_eq_left (hcut j)
  -- the two wall attachments of the link, from its clock windows
  have hcen : ∀ j, (Links.wall I (primaryKey o) j ω).1.2
      (Links.center I (primaryKey o) j (Recipes.Primary.primaryRow I i) ω) =
        Recipes.Primary.primaryRow I i - wallHeight I (primaryKey o) j ω :=
    fun j => P1.clock_cutParameter _ _
  have hlw := c.left_window
  have hrw := c.right_window
  rw [hca, hcen] at hlw
  rw [hcb, hcen] at hrw
  unfold Recipes.Primary.primaryRow at hlw hrw
  rw [hsl] at hlw hrw
  have hlw' := abs_le.mp hlw
  have hrw' := abs_le.mp hrw
  have hl : ((i : ℝ) + 1 / 2) * Recipes.Primary.slope I - Closure.Output.offsets I o ω i -
      (I.plan.g.s : ℝ) / 25 ≤ (Closure.Output.walls I o ω i).1.2 a := by
    show ((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) - wallHeight I (primaryKey o) i ω -
      (I.plan.g.s : ℝ) / 25 ≤ (Links.wall I (primaryKey o) i ω).1.2 a
    linarith [hlw'.1]
  have hau : (Closure.Output.walls I o ω i).1.2 a ≤ ((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) -
      Closure.Output.offsets I o ω i + (I.plan.g.s : ℝ) / 25 := by
    show (Links.wall I (primaryKey o) i ω).1.2 a ≤ ((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) -
      wallHeight I (primaryKey o) i ω + (I.plan.g.s : ℝ) / 25
    linarith [hlw'.2]
  have hr : (Closure.Output.walls I o ω (i + 1)).1.2 b ≤ ((i : ℝ) + 1 / 2) *
      Recipes.Primary.slope I - Closure.Output.offsets I o ω (i + 1) + (I.plan.g.s : ℝ) / 25 := by
    show (Links.wall I (primaryKey o) (i + 1) ω).1.2 b ≤ ((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) -
      wallHeight I (primaryKey o) (i + 1) ω + (I.plan.g.s : ℝ) / 25
    linarith [hrw'.2]
  have hbl : ((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) - Closure.Output.offsets I o ω (i + 1) -
      (I.plan.g.s : ℝ) / 25 ≤ (Closure.Output.walls I o ω (i + 1)).1.2 b := by
    show ((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) - wallHeight I (primaryKey o) (i + 1) ω -
      (I.plan.g.s : ℝ) / 25 ≤ (Links.wall I (primaryKey o) (i + 1) ω).1.2 b
    linarith [hrw'.1]
  have hgap : Recipes.Primary.heightRadius I + (I.plan.g.s : ℝ) / 25 <
      Recipes.Primary.slope I / 2 := by
    unfold Recipes.Primary.heightRadius Recipes.Primary.cutRadius
    rw [hsl]
    nlinarith
  have hlr := D.forward_wall_order i a b hgap hl hr
  -- the crossing piece is the attached route
  have hcp : Closure.Output.crossingPiece hPF hp hMoment hμ I o i ω =
      totalPrimaryCrossing (baselineRoad I o ω) (Closure.Output.walls I o ω)
        (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
        (Closure.Output.offsets I o ω) (Recipes.Output.two_cutRadius_lt_one I) i
        (some ((a, b), ⟨_, _, q⟩)) := by
    unfold Closure.Output.crossingPiece
    rw [hroute]
  have hcross : Deterministic.Slots.correctedPathCost I.f.h (primaryEnvironment I o ω)
      (Closure.Output.crossingPiece hPF hp hMoment hμ I o i ω)
      (cutGauge hPF hp hMoment hμ I o i ω) (cutGauge hPF hp hMoment hμ I o (i + 1) ω) =
      phasedX hPF hp hMoment hμ I (Links.primaryLink I o) i ω +
        residualArms hPF hp hMoment hμ I o i ω := by
    rw [hcp, ← hX]
    exact crossing_cost hPF hp hMoment hμ I o ω i a b D hpair q c hlr hca hcb hseg
  have hbase := baseline_cost hPF hp hMoment hμ I o ω i D hpair
  have hEb := baseline_slot_edges I o ω i D hR
  have hWs := sloped_wall_tracking (Recipes.Primary.geometry I o) (Closure.Output.walls I o ω)
    (I.n : ℝ) (Recipes.Primary.slope I / 1000) (Closure.Output.offsets I o ω) hW
  have hEc : ∀ d ∈ (Closure.Output.crossingPiece hPF hp hMoment hμ I o i ω).darts,
      (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o i ∧
        (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Gauges.retained I (primaryKey o) := by
    rw [hcp]
    exact crossing_slot_edges I o ω i a b D hWs q c hseg hlr hau hbl
  -- the cut vertices lie in their slot regions
  have hv : ∀ j, Closure.Output.cutVertex I o j ω ∈ Recipes.Output.slotRegion I o j := by
    intro j
    rw [show Closure.Output.cutVertex I o j ω = D.vertex j from (D.totalPrimaryVertex_eq j).2]
    have hb0 : (j : ℝ) - 8 * (Recipes.Primary.slope I / 1000) ≤
        (baselineRoad I o ω).1.2 ((D.pair j).1 : ℝ) := (D.baseline_cut_bounds j).1
    have hb1 : (baselineRoad I o ω).1.2 ((D.pair j).1 : ℝ) ≤
        (j : ℝ) + 8 * (Recipes.Primary.slope I / 1000) := (D.baseline_cut_bounds j).2
    exact primary_cut_mem_slotVertexRegion (Recipes.Primary.geometry I o) (baselineRoad I o ω)
      (I.n : ℝ) (Recipes.Primary.slope I / 1000) j (D.pair j).1 (hR _)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  -- the total primary walk is the selected one
  have hEs : ∀ d ∈ (Closure.Output.selectedPrimary hPF hp hMoment hμ I o i ω).darts,
      (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o i :=
    selectPrimary_edges _ _ _ _ _ (fun d hd => (hEb d hd).1) (fun d hd => (hEc d hd).1)
  have hag := boundedSlotPath_agrees (Recipes.Output.slotRegion I o)
    (Recipes.Output.slotAnchor I o) (Recipes.Output.slotEdges I o)
    (fun _ u v => latticeSegment u.val v.val) (fun j => Closure.Output.cutVertex I o j ω)
    (fun j => ⟨_, _, Closure.Output.selectedPrimary hPF hp hMoment hμ I o j ω⟩) i (hv i)
    (hv (i + 1)) ⟨rfl, rfl, hEs⟩
  have hpp : Deterministic.Slots.correctedPathCost I.f.h (World.weights ω)
      (Closure.Output.primaryPath hPF hp hMoment hμ I o i ω)
      (cutGauge hPF hp hMoment hμ I o i ω) (cutGauge hPF hp hMoment hμ I o (i + 1) ω) =
      Deterministic.Slots.correctedPathCost I.f.h (World.weights ω)
        (Closure.Output.selectedPrimary hPF hp hMoment hμ I o i ω)
        (cutGauge hPF hp hMoment hμ I o i ω) (cutGauge hPF hp hMoment hμ I o (i + 1) ω) :=
    correctedPathCost_siPath I.f.h (World.weights ω) hag.2.2 _ _
  -- primary-world costs are original costs
  have hwb : Deterministic.Slots.correctedPathCost I.f.h (World.weights ω)
      (Closure.Output.baselinePiece I o i ω) (cutGauge hPF hp hMoment hμ I o i ω)
      (cutGauge hPF hp hMoment hμ I o (i + 1) ω) =
      Deterministic.Slots.correctedPathCost I.f.h (primaryEnvironment I o ω)
        (Closure.Output.baselinePiece I o i ω) (cutGauge hPF hp hMoment hμ I o i ω)
        (cutGauge hPF hp hMoment hμ I o (i + 1) ω) :=
    correctedPathCost_congr _ _
      (fun d hd => (World.environment_retained _ _ ω (hEb d hd).2).symm) _ _
  have hwc : Deterministic.Slots.correctedPathCost I.f.h (World.weights ω)
      (Closure.Output.crossingPiece hPF hp hMoment hμ I o i ω)
      (cutGauge hPF hp hMoment hμ I o i ω) (cutGauge hPF hp hMoment hμ I o (i + 1) ω) =
      Deterministic.Slots.correctedPathCost I.f.h (primaryEnvironment I o ω)
        (Closure.Output.crossingPiece hPF hp hMoment hμ I o i ω)
        (cutGauge hPF hp hMoment hμ I o i ω) (cutGauge hPF hp hMoment hμ I o (i + 1) ω) :=
    correctedPathCost_congr _ _
      (fun d hd => (World.environment_retained _ _ ω (hEc d hd).2).symm) _ _
  have hdiff : Deterministic.Slots.correctedPathCost I.f.h (primaryEnvironment I o ω)
      (Closure.Output.baselinePiece I o i ω) (cutGauge hPF hp hMoment hμ I o i ω)
      (cutGauge hPF hp hMoment hμ I o (i + 1) ω) -
      Deterministic.Slots.correctedPathCost I.f.h (primaryEnvironment I o ω)
        (Closure.Output.crossingPiece hPF hp hMoment hμ I o i ω)
        (cutGauge hPF hp hMoment hμ I o i ω) (cutGauge hPF hp hMoment hμ I o (i + 1) ω) =
      (walkCost (primaryEnvironment I o ω) (Closure.Output.baselinePiece I o i ω) : ℝ) -
        walkCost (primaryEnvironment I o ω)
          (Closure.Output.crossingPiece hPF hp hMoment hμ I o i ω) := by
    unfold Deterministic.Slots.correctedPathCost
    ring
  rw [hbase, hcross] at hdiff
  -- the tie rule
  show Deterministic.Slots.correctedPathCost I.f.h (World.weights ω)
      (Closure.Output.primaryPath hPF hp hMoment hμ I o i ω)
      (cutGauge hPF hp hMoment hμ I o i ω) (cutGauge hPF hp hMoment hμ I o (i + 1) ω) / I.β =
    primaryMinimum hPF hp hMoment hμ I o i ω
  rw [hpp]
  unfold Closure.Output.selectedPrimary selectPrimary primaryMinimum Closure.Improvement.error
  rw [← add_div]
  split_ifs with hBL
  · rw [hwb, hbase, mul_div_cancel_right₀ _ hβ.ne']
    refine (min_eq_left ?_).symm
    rw [le_div_iff₀ hβ]
    linarith
  · rw [hwc, hcross]
    refine (min_eq_right ?_).symm
    rw [div_le_iff₀ hβ]
    linarith

/-- **The primary piece costs `Z_i`.** Almost surely, for every slot, the primary piece of the output record corrected by
the cut gauges in the original environment and normalized is `Z_i`. `hU1` is the statement that the
selected link exists and costs the infimum (`UsedLink` spelled out). -/
theorem primaryCost_ae
    (hU1 : ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
      ∀ᵐ ω ∂I.Q F, ∀ w j row,
        ((∃ o : Fin 2, ∃ i : ℤ, w = primaryKey o ∧ j = i ∧
            row = Recipes.Primary.primaryRow I i) ∨
          ∃ o side : Fin 2, ∃ i : ℤ, ∃ t : Fin 62, w = Closure.Improvement.transitionKey I o side i ∧
            j = Closure.Improvement.transitionStart side i + 1 + (t : ℕ) ∧
            row = Closure.Improvement.transitionRow I side i j) →
        ∃ κ, Closure.Output.selectedCode hPF hp hMoment hμ I w j row ω = some κ ∧
          Closure.Output.vertexCost hPF hp hMoment hμ I w j row ω κ =
            (phasedInfimum hPF hp hMoment hμ I w j row ω).toReal)
    (I : Run P p S) (hI : Closure.Improvement.Side I) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ j,
      (Closure.Output.pieces hPF hp hMoment hμ I o ω).primaryCost I.f.h (World.weights ω)
          (fun i => cutGauge hPF hp hMoment hμ I o i ω) I.β j =
        Closure.Output.alignedZ hPF hp hMoment hμ I o j ω := by
  filter_upwards [ae_baseline_tracking I hPF o, ae_primaryWall_tracking I hPF hI o,
    PilotPrimary.ae_cutHit I hPF hI o, hU1 S I hI] with ω hR hW hcut hL j
  obtain ⟨κ, hsel, hcost⟩ := hL _ _ _ (Or.inl ⟨o, j, rfl, rfl, rfl⟩)
  have hel : Closure.Output.VertexEligible I (primaryKey o) j (Recipes.Primary.primaryRow I j)
      ω κ := (Recipes.Output.firstMinimum_some hsel).1
  obtain ⟨_, hca, hcb, hseg⟩ := hel.choose_spec.choose_spec
  refine primaryCost_of_route hPF hp hMoment hμ I o ω hR hW hcut j _ _ hel.choose
    hel.choose_spec.choose ?_ hca hcb hseg ?_
  · unfold Closure.Output.primaryRoute Closure.Output.selectedLink
    rw [hsel]
    exact dite_eq_left hel
  · rw [phasedX_primaryLink hPF hp hMoment hμ I hI o j ω, ← hcost]
    unfold Closure.Output.vertexCost
    rw [dite_eq_left hel]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
