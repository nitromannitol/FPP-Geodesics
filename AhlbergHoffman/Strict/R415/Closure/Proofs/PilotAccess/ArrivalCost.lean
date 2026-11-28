/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionRoutes
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.SparePeriod
import Mathlib.Tactic

/-! # The incoming arrival costs `β C⁻`

The corrected cost of an SI path (`siCost`, end gauges `0`) is additive along `appendSI` and
`chainSI`, and a forward road portion costs its raw occurrence cost. A selected transition link
costs its `phasedCost` minus the two wall arms from the centers and the two center gauges
(`link_facts`); the link selected in each slot is the transition link, which makes `phasedCost` the transition link. Along the chain the arms between
consecutive links telescope with the center-to-center movements (`tChain_spec`). Every edge of the
route lies in the transition band (mesh height in `[−3s, 13s]`): the baseline and the spare road on
their tracking events, every wall arm between clock windows of its two ends, every link by its band
and strip. There the transition environment is the original one, so the route's cost in the
original weights telescopes against `incomingRaw` (`arrivalCost_eq`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Corrected costs of SI paths -/

/-- The corrected cost of an SI path with end gauges `0`. -/
def siCost (h : Plane →L[ℝ] ℝ) (env : Config) (q : SIPath) : ℝ :=
  (walkCost env q.walk : ℝ) - h (toPlane q.finish - toPlane q.start)

theorem appendSI_spec {q r t : SIPath} (ht : Recipes.Output.appendSI q r = some t) :
    ∃ e : q.finish = r.start, t = ⟨q.start, r.finish, q.walk.append (r.walk.copy e.symm rfl)⟩ := by
  unfold Recipes.Output.appendSI at ht
  split_ifs at ht with e
  exact ⟨e, (Option.some.inj ht).symm⟩

theorem siCost_appendSI (h : Plane →L[ℝ] ℝ) (env : Config) {q r t : SIPath}
    (ht : Recipes.Output.appendSI q r = some t) (Pd : grid.Dart → Prop)
    (hq : ∀ d ∈ q.walk.darts, Pd d) (hr : ∀ d ∈ r.walk.darts, Pd d) :
    siCost h env t = siCost h env q + siCost h env r ∧ ∀ d ∈ t.walk.darts, Pd d := by
  obtain ⟨e, rfl⟩ := appendSI_spec ht
  refine ⟨?_, PilotPrimary.darts_append_forall _ _ Pd hq
    (PilotPrimary.darts_copy_forall _ _ _ Pd hr)⟩
  have hh : h (toPlane r.finish - toPlane q.start) =
      h (toPlane q.finish - toPlane q.start) + h (toPlane r.finish - toPlane r.start) := by
    rw [← map_add, e]
    congr 1
    abel
  simp only [siCost, Glue.walkCost_append, Deterministic.Replacement.walkCost_copy_eq,
    NNReal.coe_add]
  rw [hh]
  ring

theorem siCost_chainSI (h : Plane →L[ℝ] ℝ) (env : Config) (Pd : grid.Dart → Prop) :
    ∀ (l : List SIPath) (q t : SIPath), Recipes.Output.chainSI q l = some t →
      (∀ d ∈ q.walk.darts, Pd d) → (∀ r ∈ l, ∀ d ∈ r.walk.darts, Pd d) →
      siCost h env t = siCost h env q + (l.map (siCost h env)).sum ∧ ∀ d ∈ t.walk.darts, Pd d
  | [], q, t, ht, hq, _ => by
    simp only [Recipes.Output.chainSI, Option.some.injEq] at ht
    subst ht
    exact ⟨by simp, hq⟩
  | r :: l, q, t, ht, hq, hl => by
    simp only [Recipes.Output.chainSI] at ht
    obtain ⟨qr, hqr, ht'⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨hc, hd⟩ := siCost_appendSI h env hqr Pd hq (hl r List.mem_cons_self)
    obtain ⟨hc', hd'⟩ := siCost_chainSI h env Pd l qr t ht' hd
      (fun r' hr' => hl r' (List.mem_cons_of_mem _ hr'))
    refine ⟨?_, hd'⟩
    rw [hc', hc, List.map_cons, List.sum_cons]
    ring

theorem forwardSI_spec {R : ParametrizedWalk} {a b : ℤ} {q : SIPath}
    (hq : Recipes.Output.forwardSI R a b = some q) :
    ∃ hab : a ≤ b, q = ⟨_, _, Deterministic.Slots.forwardPortion R a b hab⟩ := by
  unfold Recipes.Output.forwardSI at hq
  split_ifs at hq with hab
  exact ⟨hab, (Option.some.inj hq).symm⟩

theorem siCost_forwardPortion (h : Plane →L[ℝ] ℝ) (env : Config) (R : ParametrizedWalk)
    (a b : ℤ) (hab : a ≤ b) :
    siCost h env ⟨_, _, Deterministic.Slots.forwardPortion R a b hab⟩ =
      P2.rawOccurrenceCost h env R a b := by
  have e := Deterministic.Slots.correctedPathCost_forwardPortion h env R a b hab 0 0
  simp only [Deterministic.Slots.correctedPathCost, sub_zero, add_zero] at e
  exact e

/-! ### The transition band -/

/-- A point of the transition band: mesh height in `[−3s, 13s]`. -/
def TransPoint (I : Run P p S) (o : Fin 2) (X : Plane) : Prop :=
  -3 * (I.plan.g.s : ℝ) ≤ networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • X) 1 ∧
    networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • X) 1 ≤ 13 * (I.plan.g.s : ℝ)

theorem meshPoint_transition_snd (I : Run P p S) (o side : Fin 2) (i : ℤ) (x : Plane) :
    (Gauges.meshPoint I (transitionKey I o side i) x).2 =
      networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • x) 1 := by
  rw [PilotPrimary.transitionKey_eq, PilotPrimary.meshPoint_snd_worldKey, smul_sub, map_sub,
    Pi.sub_apply, PilotPrimary.abFrame_periods_transverse, sub_zero]
  have h := (PilotPrimary.meshPoint_primaryKey I o x).2
  rw [show primaryKey o = Gauges.worldKey WorldKind.primary o 0 from rfl,
    PilotPrimary.meshPoint_snd_worldKey, R418.toPlane_zero', sub_zero] at h
  exact h

theorem retained_of_transPoint (I : Run P p S) (o side : Fin 2) (i : ℤ) (u v : ℤ × ℤ)
    (huv : grid.Adj u v) (hu : TransPoint I o (toPlane u)) (hv : TransPoint I o (toPlane v)) :
    (⟨s(u, v), huv⟩ : Edge) ∈ Gauges.retained I (transitionKey I o side i) :=
  PilotPrimary.mem_retained_of I _ _ rfl
    (PilotPrimary.retainedRegion_transition I o side i _
      (by rw [meshPoint_transition_snd]; exact hu))
    (PilotPrimary.retainedRegion_transition I o side i _
      (by rw [meshPoint_transition_snd]; exact hv))

theorem walk_transition_edges (I : Run P p S) (o side : Fin 2) (i : ℤ) {x y : ℤ × ℤ}
    (q : grid.Walk x y)
    (hq : ∀ (k : Fin q.length) (θ : unitInterval), TransPoint I o (finiteWalkPoint q k θ)) :
    ∀ d ∈ q.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Gauges.retained I (transitionKey I o side i) :=
  PilotPrimary.walk_edges_of_points q _ (TransPoint I o)
    (fun u v huv hu hv => retained_of_transPoint I o side i u v huv hu hv) hq

theorem portion_transition_edges (I : Run P p S) (o side : Fin 2) (i : ℤ) (R : ParametrizedWalk)
    (a b : ℤ) (hab : a ≤ b) (hR : ∀ u : ℝ, (a : ℝ) ≤ u → u ≤ b → TransPoint I o (walkPoint R u)) :
    ∀ d ∈ (Deterministic.Slots.forwardPortion R a b hab).darts,
      (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Gauges.retained I (transitionKey I o side i) := by
  rw [Deterministic.Slots.forwardPortion, SimpleGraph.Walk.darts_copy]
  apply walk_transition_edges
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

/-! ### Points of the band -/

/-- The incoming rows measured from the transition world's start. -/
theorem transitionRow_zero (I : Run P p S) (i J : ℤ) :
    Closure.Improvement.transitionRow I 0 i J = ((J : ℝ) - i + 1 / 2) * (I.plan.g.s : ℝ) +
      10 * (I.plan.g.s : ℝ) * (((J : ℝ) - i + 1 / 2) / 64) := by
  unfold Closure.Improvement.transitionRow transitionRowAbs incomingRow
  rw [ite_eq_left rfl]
  change ((J : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) +
      10 * (I.plan.g.s : ℝ) * (((J : ℝ) + 1 / 2 - i) / 64) - i * (I.plan.g.s : ℝ) = _
  ring

theorem baseline_transPoint (I : Run P p S) (o : Fin 2) (R : ParametrizedWalk)
    (hR : ∀ u, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint R u -
      R.1.2 u • Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (u : ℝ) : TransPoint I o (walkPoint R u) := by
  have hs := PilotPrimary.slope_pos I
  have h := network_tracking_coordinates (Recipes.Primary.geometry I o) R (I.n : ℝ) _ hR u
  have h1 := abs_le.mp h.2
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  rw [hsl] at h1
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

theorem spare_transPoint (I : Run P p S) (o : Fin 2) (R : ParametrizedWalk)
    (hR : ∀ u, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint R u -
      (R.1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
        (10 * Recipes.Primary.slope I) • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
      Recipes.Primary.slope I / 1000) (u : ℝ) : TransPoint I o (walkPoint R u) := by
  have hs := PilotPrimary.slope_pos I
  have hn := (norm_networkFrame_le_two (Recipes.Primary.geometry I o) _).trans
    (mul_le_mul_of_nonneg_left (hR u) (by norm_num))
  have hy := (norm_le_pi_norm (networkFrame (Recipes.Primary.geometry I o)
    ((1 / (I.n : ℝ)) • walkPoint R u - (R.1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
      (10 * Recipes.Primary.slope I) • Roads.directionB (Recipes.Primary.geometry I o)))) 1).trans hn
  simp only [map_sub, map_add, map_smul, networkFrame_directionA, networkFrame_directionB,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_zero, mul_one, zero_add,
    Real.norm_eq_abs] at hy
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  rw [hsl] at hy
  have h1 := abs_le.mp hy
  unfold TransPoint
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- Points of a tracked wall at column `j` whose height `θ + clock − s j` lies in the band. -/
theorem wall_transPoint (I : Run P p S) (o : Fin 2) (j : ℤ) (W : ParametrizedWalk) (θ : ℝ)
    (hW : ∀ u, |slopedFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • walkPoint W u) 0 -
        j| ≤ 4 * (Recipes.Primary.slope I / 1000) ∧
      |slopedFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • walkPoint W u) 1 -
        (θ + W.1.2 u)| ≤ 4 * (Recipes.Primary.slope I / 1000))
    (u : ℝ)
    (hlo : -3 * (I.plan.g.s : ℝ) + (1 + (I.plan.g.s : ℝ)) * (4 * ((I.plan.g.s : ℝ) / 1000)) ≤
      θ + W.1.2 u - (I.plan.g.s : ℝ) * j)
    (hhi : θ + W.1.2 u - (I.plan.g.s : ℝ) * j ≤
      13 * (I.plan.g.s : ℝ) - (1 + (I.plan.g.s : ℝ)) * (4 * ((I.plan.g.s : ℝ) / 1000))) :
    TransPoint I o (walkPoint W u) := by
  have hs := PilotPrimary.slope_pos I
  have hgs : ((Recipes.Primary.geometry I o).s : ℝ) = (I.plan.g.s : ℝ) :=
    Recipes.Primary.geometry_s_real I o
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have ht := vertical_tracking_transverse W (slopedFrame (Recipes.Primary.geometry I o))
    (I.n : ℝ) ((Recipes.Primary.geometry I o).s : ℝ) j θ _ hW u
  rw [slopedFrame_transverse, hgs, abs_of_pos hs, hsl] at ht
  have ht' := abs_le.mp ht
  exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩

/-- The lift of the row of wall `J` of the transition `(side, i)` above the column line. -/
def rowLift (I : Run P p S) (side : Fin 2) (i J : ℤ) : ℝ :=
  Closure.Improvement.transitionRow I side i J - (I.plan.g.s : ℝ) * ((J : ℝ) - i + 1 / 2)

/-- Points of a chain link of the transition `(side, i)` at wall `J`, whose row lift lies in
`[0, 10s]`, lie in the band. -/
theorem link_transPoint (I : Run P p S) (o side : Fin 2) (i J : ℤ)
    (hL : 0 ≤ rowLift I side i J ∧ rowLift I side i J ≤ 10 * (I.plan.g.s : ℝ)) (X : Plane)
    (hband : |(Links.coordinates I (transitionKey I o side i) X).2 -
      Closure.Improvement.transitionRow I side i J| ≤ (I.plan.g.s : ℝ) / 50)
    (hstrip : Links.columnCoordinate I (transitionKey I o side i) J *
        (1 - (I.plan.g.s : ℝ) ^ 2) - (I.plan.g.s : ℝ) / 20 ≤
          (Links.coordinates I (transitionKey I o side i) X).1 ∧
      (Links.coordinates I (transitionKey I o side i) X).1 ≤
        (Links.columnCoordinate I (transitionKey I o side i) J + 1) *
          (1 - (I.plan.g.s : ℝ) ^ 2) + (I.plan.g.s : ℝ) / 20) :
    TransPoint I o X := by
  have hs := PilotPrimary.slope_pos I
  have hs1 := PilotPrimary.slope_lt I
  have hcol : Links.columnCoordinate I (transitionKey I o side i) J = (J : ℝ) - i :=
    Links.columnCoordinate_transitionWorld I o side i J
  have hc := Links.coordinates_eq_meshPoint I (transitionKey I o side i) X
  rw [hc] at hband hstrip
  dsimp only at hband hstrip
  rw [meshPoint_transition_snd] at hband
  rw [hcol] at hstrip
  have hb := abs_le.mp hband
  unfold rowLift at hL
  set A := (Gauges.meshPoint I (transitionKey I o side i) X).1 with hA
  set B := networkFrame (Recipes.Primary.geometry I o) ((1 / (I.n : ℝ)) • X) 1 with hB
  have hD : (15 : ℝ) / 16 ≤ 1 - (I.plan.g.s : ℝ) ^ 2 := by nlinarith
  have hA1 : (J : ℝ) - i - 1 / 10 ≤ A := by nlinarith [hstrip.1]
  have hA2 : A ≤ (J : ℝ) - i + 1 + 1 / 10 := by nlinarith [hstrip.2]
  have hm1 := mul_le_mul_of_nonneg_left hA1 hs.le
  have hm2 := mul_le_mul_of_nonneg_left hA2 hs.le
  exact ⟨by linarith, by linarith⟩

/-! ### Links and chains -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem tLink_spec (I : Run P p S) (o side : Fin 2) (i J : ℤ) (y : ℝ) (ω : I.Ω)
    {l : (ℤ × ℤ) × SIPath}
    (hl : Closure.Output.tLink hPF hp hMoment hμ I o side i J y ω = some l) :
    ∃ (κ : Closure.Output.RelCode)
      (hel : Closure.Output.VertexEligible I (transitionKey I o side i) J y ω κ),
      Closure.Output.selectedCode hPF hp hMoment hμ I (transitionKey I o side i) J y ω = some κ ∧
      l = (((Closure.Output.absCode I (transitionKey I o side i) J y ω κ).1,
        (Closure.Output.absCode I (transitionKey I o side i) J y ω κ).2.1), ⟨_, _, hel.choose⟩) := by
  unfold Closure.Output.tLink Closure.Output.selectedLink at hl
  obtain ⟨κ, hκ, hl'⟩ := Option.bind_eq_some_iff.mp hl
  split_ifs at hl' with hel
  exact ⟨κ, hel, hκ, (Option.some.inj hl').symm⟩

/-- A selected link of the transition `(side, i)` at wall `J`: its edges are retained, its two
attachments lie in their clock windows, and its corrected cost is the vertex cost minus the two
arms from the centers and the two center gauges. -/
theorem link_facts (I : Run P p S) (o side : Fin 2) (i J : ℤ)
    (hL : 0 ≤ rowLift I side i J ∧ rowLift I side i J ≤ 10 * (I.plan.g.s : ℝ)) (ω : I.Ω)
    (κ : Closure.Output.RelCode)
    (hel : Closure.Output.VertexEligible I (transitionKey I o side i) J
      (Closure.Improvement.transitionRow I side i J) ω κ) :
    (∀ d ∈ hel.choose.darts,
      (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Gauges.retained I (transitionKey I o side i)) ∧
    |(transitionWall I o side i J ω).1.2
        ((Closure.Output.absCode I (transitionKey I o side i) J
          (Closure.Improvement.transitionRow I side i J) ω κ).1 : ℝ) -
      (Closure.Improvement.transitionRow I side i J -
        wallHeight I (transitionKey I o side i) J ω)| ≤ (I.plan.g.s : ℝ) / 25 ∧
    |(transitionWall I o side i (J + 1) ω).1.2
        ((Closure.Output.absCode I (transitionKey I o side i) J
          (Closure.Improvement.transitionRow I side i J) ω κ).2.1 : ℝ) -
      (Closure.Improvement.transitionRow I side i J -
        wallHeight I (transitionKey I o side i) (J + 1) ω)| ≤ (I.plan.g.s : ℝ) / 25 ∧
    siCost I.f.h (transitionEnvironment I o side i ω) ⟨_, _, hel.choose⟩ =
      Closure.Output.vertexCost hPF hp hMoment hμ I (transitionKey I o side i) J
          (Closure.Improvement.transitionRow I side i J) ω κ -
        P2.rawOccurrenceCost I.f.h (transitionEnvironment I o side i ω)
          (transitionWall I o side i J ω)
          (transitionCenter I o side i J (Closure.Improvement.transitionRow I side i J) ω)
          ((Closure.Output.absCode I (transitionKey I o side i) J
            (Closure.Improvement.transitionRow I side i J) ω κ).1 : ℝ) -
        P2.rawOccurrenceCost I.f.h (transitionEnvironment I o side i ω)
          (transitionWall I o side i (J + 1) ω)
          ((Closure.Output.absCode I (transitionKey I o side i) J
            (Closure.Improvement.transitionRow I side i J) ω κ).2.1 : ℝ)
          (transitionCenter I o side i (J + 1) (Closure.Improvement.transitionRow I side i J) ω) -
        transitionCenterGauge hPF hp hMoment hμ I o side i J
          (Closure.Improvement.transitionRow I side i J) ω +
        transitionCenterGauge hPF hp hMoment hμ I o side i (J + 1)
          (Closure.Improvement.transitionRow I side i J) ω := by
  obtain ⟨_, hca, hcb, hseg⟩ := hel.choose_spec.choose_spec
  have hcen : ∀ j, (Links.wall I (transitionKey I o side i) j ω).1.2
      (Links.center I (transitionKey I o side i) j (Closure.Improvement.transitionRow I side i J)
        ω) = Closure.Improvement.transitionRow I side i J -
          wallHeight I (transitionKey I o side i) j ω :=
    fun j => P1.clock_cutParameter _ _
  have hlw := hel.choose_spec.choose.left_window
  have hrw := hel.choose_spec.choose.right_window
  rw [hca, hcen] at hlw
  rw [hcb, hcen] at hrw
  refine ⟨?_, hlw, hrw, ?_⟩
  · apply walk_transition_edges
    intro k θ
    obtain ⟨k', hk'⟩ := PilotPrimary.crossing_point I _ _ _ ω hel.choose_spec.choose hel.choose
      hseg k θ
    rw [← hk']
    exact link_transPoint I o side i J hL _ (hel.choose_spec.choose.band k' θ)
      (hel.choose_spec.choose.strip k' θ)
  · unfold Closure.Output.vertexCost
    rw [dite_eq_left hel]
    simp only [siCost, phasedCost, transitionCenterGauge, transitionCenter, transitionWall,
      transitionEnvironment]
    rw [PilotOutput.walkCost_of_segments _ hel.choose_spec.choose.path hel.choose hseg, hca, hcb]
    simp only [P1.walkPoint_int]
    ring

/-- The corrected value of the first `m + 1` links of the chain of the transition `(side, i)`
starting after wall `k`, with first attachment `a` and last attachment `b`. -/
def chainValue (I : Run P p S) (o side : Fin 2) (i k : ℤ) (ω : I.Ω) (m : ℕ) (a b : ℤ) : ℝ :=
  (∑ t ∈ Finset.range (m + 1),
      transitionLink hPF hp hMoment hμ I o side i (k + 1 + (t : ℤ)) ω) +
    (∑ t ∈ Finset.range m, Deterministic.Slots.correctedOccurrenceCost I.f.h
      (transitionEnvironment I o side i ω) (transitionWall I o side i (k + 2 + (t : ℤ)) ω)
      (phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o side i) (k + 2 + (t : ℤ)) ω)
      (transitionCenter I o side i (k + 2 + (t : ℤ))
        (Closure.Improvement.transitionRow I side i (k + 1 + (t : ℤ))) ω)
      (transitionCenter I o side i (k + 2 + (t : ℤ))
        (Closure.Improvement.transitionRow I side i (k + 2 + (t : ℤ))) ω)) -
    P2.rawOccurrenceCost I.f.h (transitionEnvironment I o side i ω)
      (transitionWall I o side i (k + 1) ω)
      (transitionCenter I o side i (k + 1) (Closure.Improvement.transitionRow I side i (k + 1)) ω)
      (a : ℝ) -
    P2.rawOccurrenceCost I.f.h (transitionEnvironment I o side i ω)
      (transitionWall I o side i (k + 1 + (m : ℤ) + 1) ω) (b : ℝ)
      (transitionCenter I o side i (k + 1 + (m : ℤ) + 1)
        (Closure.Improvement.transitionRow I side i (k + 1 + (m : ℤ))) ω) -
    transitionCenterGauge hPF hp hMoment hμ I o side i (k + 1)
      (Closure.Improvement.transitionRow I side i (k + 1)) ω +
    transitionCenterGauge hPF hp hMoment hμ I o side i (k + 1 + (m : ℤ) + 1)
      (Closure.Improvement.transitionRow I side i (k + 1 + (m : ℤ))) ω

/-- **The chain of a transition.** Its edges are retained in the transition world, its end
attachments lie in their clock windows, and its corrected cost is `chainValue`. -/
theorem tChain_spec (I : Run P p S) (o side : Fin 2) (i k : ℤ) (ω : I.Ω)
    (hU1 : ∀ J, k + 1 ≤ J → J ≤ k + 62 → ∃ κ,
      Closure.Output.selectedCode hPF hp hMoment hμ I (transitionKey I o side i) J
          (Closure.Improvement.transitionRow I side i J) ω = some κ ∧
        Closure.Output.vertexCost hPF hp hMoment hμ I (transitionKey I o side i) J
          (Closure.Improvement.transitionRow I side i J) ω κ =
          transitionLink hPF hp hMoment hμ I o side i J ω)
    (hWs : ∀ (J : ℤ) (u : ℝ),
      |slopedFrame (Recipes.Primary.geometry I o)
          ((1 / (I.n : ℝ)) • walkPoint (transitionWall I o side i J ω) u) 0 - J| ≤
          4 * (Recipes.Primary.slope I / 1000) ∧
        |slopedFrame (Recipes.Primary.geometry I o)
          ((1 / (I.n : ℝ)) • walkPoint (transitionWall I o side i J ω) u) 1 -
          ((wallHeight I (transitionKey I o side i) J ω + i * (I.plan.g.s : ℝ)) +
            (transitionWall I o side i J ω).1.2 u)| ≤ 4 * (Recipes.Primary.slope I / 1000))
    (hL : ∀ J, k + 1 ≤ J → J ≤ k + 62 →
      0 ≤ rowLift I side i J ∧ rowLift I side i J ≤ 10 * (I.plan.g.s : ℝ)) :
    ∀ m : ℕ, m ≤ 61 → ∀ c, Closure.Output.tChain hPF hp hMoment hμ I o side i k
        (Closure.Improvement.transitionRow I side i) ω m = some c →
      (∀ d ∈ c.2.2.walk.darts,
        (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Gauges.retained I (transitionKey I o side i)) ∧
      (transitionWall I o side i (k + 1) ω).1.2 (c.1.1 : ℝ) ≤
        Closure.Improvement.transitionRow I side i (k + 1) -
          wallHeight I (transitionKey I o side i) (k + 1) ω + (I.plan.g.s : ℝ) / 25 ∧
      Closure.Improvement.transitionRow I side i (k + 1 + (m : ℤ)) -
          wallHeight I (transitionKey I o side i) (k + 1 + (m : ℤ) + 1) ω -
            (I.plan.g.s : ℝ) / 25 ≤
        (transitionWall I o side i (k + 1 + (m : ℤ) + 1) ω).1.2 (c.2.1.2 : ℝ) ∧
      siCost I.f.h (transitionEnvironment I o side i ω) c.2.2 =
        chainValue hPF hp hMoment hμ I o side i k ω m c.1.1 c.2.1.2 := by
  have hs := PilotPrimary.slope_pos I
  have hs1 := PilotPrimary.slope_lt I
  have hss : (I.plan.g.s : ℝ) * (I.plan.g.s : ℝ) ≤ (I.plan.g.s : ℝ) / 4 := by nlinarith
  intro m
  induction m with
  | zero =>
    intro _ c hc
    simp only [Closure.Output.tChain] at hc
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨κ, hel, hκ, rfl⟩ := tLink_spec hPF hp hMoment hμ I o side i (k + 1) _ ω hl
    obtain ⟨hd, hwa, hwb, hcost⟩ :=
      link_facts hPF hp hMoment hμ I o side i (k + 1) (hL (k + 1) le_rfl (by omega)) ω κ hel
    obtain ⟨κ', hκ', hTL⟩ := hU1 (k + 1) le_rfl (by omega)
    obtain rfl : κ' = κ := Option.some.inj (hκ'.symm.trans hκ)
    dsimp only
    refine ⟨hd, by linarith [(abs_le.mp hwa).2], ?_, ?_⟩
    · simp only [Nat.cast_zero, add_zero]
      linarith [(abs_le.mp hwb).1]
    · rw [hcost, hTL]
      simp only [chainValue, Nat.cast_zero, add_zero, zero_add, Finset.sum_range_one,
        Finset.sum_range_zero]
  | succ m ih =>
    intro hm c' hc'
    simp only [Closure.Output.tChain] at hc'
    obtain ⟨c, hc, h1⟩ := Option.bind_eq_some_iff.mp hc'
    obtain ⟨l, hl, h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨arm, harm, h3⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨path, hpath, rfl⟩ := Option.map_eq_some_iff.mp h3
    obtain ⟨hd, hwa, hwb, hcost⟩ := ih (by omega) c hc
    have e1 : k + 1 + ((m + 1 : ℕ) : ℤ) = k + 1 + (m : ℤ) + 1 := by push_cast; ring
    rw [e1] at hl harm
    obtain ⟨κ, hel, hκ, rfl⟩ := tLink_spec hPF hp hMoment hμ I o side i _ _ ω hl
    obtain ⟨hd', hwa', hwb', hcost'⟩ := link_facts hPF hp hMoment hμ I o side i
      (k + 1 + (m : ℤ) + 1) (hL _ (by omega) (by omega)) ω κ hel
    obtain ⟨κ', hκ', hTL⟩ := hU1 (k + 1 + (m : ℤ) + 1) (by omega) (by omega)
    obtain rfl : κ' = κ := Option.some.inj (hκ'.symm.trans hκ)
    dsimp only at harm
    obtain ⟨hab, rfl⟩ := forwardSI_spec harm
    -- the arm between the two links is in the band
    have hda := portion_transition_edges I o side i
      (transitionWall I o side i (k + 1 + (m : ℤ) + 1) ω) _ _ hab (fun u hu₀ hu₁ => by
        have hc0 := (transitionWall I o side i (k + 1 + (m : ℤ) + 1) ω).2.2.1 hu₀
        have hc1 := (transitionWall I o side i (k + 1 + (m : ℤ) + 1) ω).2.2.1 hu₁
        have hu := (abs_le.mp hwa').2
        have hl1 := (hL (k + 1 + (m : ℤ)) (by omega) (by omega)).1
        have hl2 := (hL (k + 1 + (m : ℤ) + 1) (by omega) (by omega)).2
        unfold rowLift at hl1 hl2
        push_cast at hl1 hl2
        refine wall_transPoint I o (k + 1 + (m : ℤ) + 1) _ _ (hWs (k + 1 + (m : ℤ) + 1)) u ?_ ?_
        · push_cast
          linarith
        · push_cast
          linarith)
    obtain ⟨hpc, hpd⟩ := siCost_chainSI I.f.h (transitionEnvironment I o side i ω) _ _ _ _ hpath
      hd (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hda
        · exact hd')
    dsimp only
    refine ⟨hpd, hwa, ?_, ?_⟩
    · rw [e1]
      linarith [(abs_le.mp hwb').1]
    · rw [hpc]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [hcost, hcost', hTL, siCost_forwardPortion]
      simp only [chainValue, Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ m]
      rw [e1, show k + 2 + (m : ℤ) = k + 1 + (m : ℤ) + 1 by ring]
      simp only [Deterministic.Slots.correctedOccurrenceCost, transitionCenterGauge,
        phasedInterpolatedGauge, transitionEnvironment, transitionWall, P2.rawOccurrenceCost]
      ring

theorem transitionStart_zero (k : ℤ) : transitionStart 0 k = k := by
  unfold transitionStart
  exact ite_eq_left rfl

/-- **The incoming route of slot `k`.** Its edges are retained in the transition world and its
corrected cost there is the baseline piece, the chain ends and the chain interior. -/
theorem incomingRoute_spec (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω)
    (hU1 : ∀ J, k + 1 ≤ J → J ≤ k + 62 → ∃ κ,
      Closure.Output.selectedCode hPF hp hMoment hμ I (transitionKey I o 0 k) J
          (Closure.Improvement.transitionRow I 0 k J) ω = some κ ∧
        Closure.Output.vertexCost hPF hp hMoment hμ I (transitionKey I o 0 k) J
          (Closure.Improvement.transitionRow I 0 k J) ω κ =
          transitionLink hPF hp hMoment hμ I o 0 k J ω)
    (hWs : ∀ (J : ℤ) (u : ℝ),
      |slopedFrame (Recipes.Primary.geometry I o)
          ((1 / (I.n : ℝ)) • walkPoint (transitionWall I o 0 k J ω) u) 0 - J| ≤
          4 * (Recipes.Primary.slope I / 1000) ∧
        |slopedFrame (Recipes.Primary.geometry I o)
          ((1 / (I.n : ℝ)) • walkPoint (transitionWall I o 0 k J ω) u) 1 -
          ((wallHeight I (transitionKey I o 0 k) J ω + k * (I.plan.g.s : ℝ)) +
            (transitionWall I o 0 k J ω).1.2 u)| ≤ 4 * (Recipes.Primary.slope I / 1000))
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hF : ∃ a b, P1.windowMeeting (((k + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((k + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((k + 1 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 0 k) (k + 1) ω - Recipes.Primary.heightRadius I)
        ((((k + 1 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 0 k) (k + 1) ω + Recipes.Primary.heightRadius I)
        (baselineRoad I o ω, Links.wall I (transitionKey I o 0 k) (k + 1) ω) a b)
    (hE : ∃ a b, P1.windowMeeting (((k + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((k + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((k + 63 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 0 k) (k + 63) ω - Recipes.Primary.heightRadius I)
        ((((k + 63 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 0 k) (k + 63) ω + Recipes.Primary.heightRadius I)
        (spareRoad I o ω, Links.wall I (transitionKey I o 0 k) (k + 63) ω) a b)
    {q : ℤ × SIPath} (hq : Closure.Output.incomingRoute hPF hp hMoment hμ I o k ω = some q) :
    q.1 = (transitionMeeting I o 0 k (spareRoad I o ω) (10 * Recipes.Primary.slope I)
        (k + 63) ω).1 ∧
      (∀ d ∈ q.2.walk.darts,
        (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Gauges.retained I (transitionKey I o 0 k)) ∧
      siCost I.f.h (transitionEnvironment I o 0 k ω) q.2 =
        P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 0 k ω) (baselineRoad I o ω)
            ((Closure.Output.totalCut I o k ω : ℤ) : ℝ)
            ((transitionMeeting I o 0 k (baselineRoad I o ω) 0 (k + 1) ω).1 : ℝ) +
          chainEnds hPF hp hMoment hμ I o 0 k
            (transitionMeeting I o 0 k (baselineRoad I o ω) 0 (k + 1) ω).2
            (transitionMeeting I o 0 k (spareRoad I o ω) (10 * Recipes.Primary.slope I)
              (k + 63) ω).2 ω +
          chainInterior hPF hp hMoment hμ I o 0 k ω := by
  have hs := PilotPrimary.slope_pos I
  have hs1 := PilotPrimary.slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hδ : Recipes.Primary.heightRadius I =
      (1 + (I.plan.g.s : ℝ)) * (8 * ((I.plan.g.s : ℝ) / 1000)) := rfl
  unfold Closure.Output.incomingRoute at hq
  obtain ⟨c, hc, h1⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨p₀, hp₀, h2⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨p₁, hp₁, h3⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨pₑ, hpₑ, h4⟩ := Option.bind_eq_some_iff.mp h3
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h4
  have hL0 : ∀ J, k + 1 ≤ J → J ≤ k + 62 →
      0 ≤ rowLift I 0 k J ∧ rowLift I 0 k J ≤ 10 * (I.plan.g.s : ℝ) := by
    intro J h1 h2
    have h1' : (k : ℝ) + 1 ≤ J := by exact_mod_cast h1
    have h2' : (J : ℝ) ≤ k + 62 := by exact_mod_cast h2
    unfold rowLift
    rw [transitionRow_zero]
    constructor
    · nlinarith
    · nlinarith
  obtain ⟨hdc, hwa, hwb, hcost⟩ :=
    tChain_spec hPF hp hMoment hμ I o 0 k k ω hU1 hWs hL0 61 le_rfl c hc
  have e63 : k + 1 + ((61 : ℕ) : ℤ) + 1 = k + 63 := by push_cast; ring
  have e62 : k + 1 + ((61 : ℕ) : ℤ) = k + 62 := by push_cast; ring
  rw [e63, e62] at hwb
  obtain ⟨h₀, rfl⟩ := forwardSI_spec hp₀
  obtain ⟨h₁, rfl⟩ := forwardSI_spec hp₁
  obtain ⟨h₂, rfl⟩ := forwardSI_spec hpₑ
  -- the two meeting windows
  have hFw := PilotPrimary.meetPair_spec _ _ _ _ _ _ hF
  have hEw := PilotPrimary.meetPair_spec _ _ _ _ _ _ hE
  have F3 : (((k + 1 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
      wallHeight I (transitionKey I o 0 k) (k + 1) ω - Recipes.Primary.heightRadius I ≤
      (transitionWall I o 0 k (k + 1) ω).1.2
        ((transitionMeeting I o 0 k (baselineRoad I o ω) 0 (k + 1) ω).2 : ℝ) := hFw.2.2.1
  have E4 : (transitionWall I o 0 k (k + 63) ω).1.2
      ((transitionMeeting I o 0 k (spareRoad I o ω) (10 * Recipes.Primary.slope I) (k + 63) ω).2 :
        ℝ) ≤
      (((k + 63 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
        wallHeight I (transitionKey I o 0 k) (k + 63) ω + Recipes.Primary.heightRadius I :=
    hEw.2.2.2.1
  rw [hsl, hδ] at F3
  push_cast at F3 E4
  have hr1 := transitionRow_zero I k (k + 1)
  have hr62 := transitionRow_zero I k (k + 62)
  push_cast at hr1 hr62
  -- every piece is in the band
  have hd₀ := portion_transition_edges I o 0 k (baselineRoad I o ω) _ _ h₀
    (fun u _ _ => baseline_transPoint I o _ hR u)
  have hd₁ := portion_transition_edges I o 0 k (transitionWall I o 0 k (k + 1) ω) _ _ h₁
    (fun u hu₀ hu₁ => by
      have hc0 := (transitionWall I o 0 k (k + 1) ω).2.2.1 hu₀
      have hc1 := (transitionWall I o 0 k (k + 1) ω).2.2.1 hu₁
      refine wall_transPoint I o (k + 1) _ _ (hWs (k + 1)) u ?_ ?_
      · push_cast
        nlinarith [mul_pos hs hs]
      · push_cast
        nlinarith [mul_pos hs hs])
  have hdₑ := portion_transition_edges I o 0 k (transitionWall I o 0 k (k + 63) ω) _ _ h₂
    (fun u hu₀ hu₁ => by
      have hc0 := (transitionWall I o 0 k (k + 63) ω).2.2.1 hu₀
      have hc1 := (transitionWall I o 0 k (k + 63) ω).2.2.1 hu₁
      refine wall_transPoint I o (k + 63) _ _ (hWs (k + 63)) u ?_ ?_
      · push_cast
        nlinarith [mul_pos hs hs]
      · push_cast
        nlinarith [mul_pos hs hs])
  obtain ⟨hrc, hrd⟩ := siCost_chainSI I.f.h (transitionEnvironment I o 0 k ω) _ _ _ _ hr hd₀
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hd₁
      · exact hdc
      · exact hdₑ)
  refine ⟨rfl, hrd, ?_⟩
  rw [hrc]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hcost, siCost_forwardPortion, siCost_forwardPortion, siCost_forwardPortion]
  simp only [chainValue, chainEnds, chainInterior, transitionStart_zero]
  rw [Fin.sum_univ_eq_sum_range
      (fun n : ℕ => transitionLink hPF hp hMoment hμ I o 0 k (k + 1 + (n : ℤ)) ω) 62,
    Fin.sum_univ_eq_sum_range (fun n : ℕ => Deterministic.Slots.correctedOccurrenceCost I.f.h
      (transitionEnvironment I o 0 k ω) (transitionWall I o 0 k (k + 2 + (n : ℤ)) ω)
      (phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o 0 k) (k + 2 + (n : ℤ)) ω)
      (transitionCenter I o 0 k (k + 2 + (n : ℤ))
        (Closure.Improvement.transitionRow I 0 k (k + 1 + (n : ℤ))) ω)
      (transitionCenter I o 0 k (k + 2 + (n : ℤ))
        (Closure.Improvement.transitionRow I 0 k (k + 2 + (n : ℤ))) ω)) 61, e63, e62]
  simp only [P2.rawOccurrenceCost]
  ring

/-- **The arrival cost of slot `k`** at one world point, from the route's telescoping, the band and
the cut of I6. -/
theorem arrivalCost_eq (I : Run P p S) (o : Fin 2) (ω : I.Ω) (k : ℤ)
    (hU1 : ∀ J, k + 1 ≤ J → J ≤ k + 62 → ∃ κ,
      Closure.Output.selectedCode hPF hp hMoment hμ I (transitionKey I o 0 k) J
          (Closure.Improvement.transitionRow I 0 k J) ω = some κ ∧
        Closure.Output.vertexCost hPF hp hMoment hμ I (transitionKey I o 0 k) J
          (Closure.Improvement.transitionRow I 0 k J) ω κ =
          transitionLink hPF hp hMoment hμ I o 0 k J ω)
    (hWs : ∀ (J : ℤ) (u : ℝ),
      |slopedFrame (Recipes.Primary.geometry I o)
          ((1 / (I.n : ℝ)) • walkPoint (transitionWall I o 0 k J ω) u) 0 - J| ≤
          4 * (Recipes.Primary.slope I / 1000) ∧
        |slopedFrame (Recipes.Primary.geometry I o)
          ((1 / (I.n : ℝ)) • walkPoint (transitionWall I o 0 k J ω) u) 1 -
          ((wallHeight I (transitionKey I o 0 k) J ω + k * (I.plan.g.s : ℝ)) +
            (transitionWall I o 0 k J ω).1.2 u)| ≤ 4 * (Recipes.Primary.slope I / 1000))
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hSp : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (spareRoad I o ω) u -
        ((spareRoad I o ω).1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
          (10 * Recipes.Primary.slope I) • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hcut : ∀ j, CutHit I o j ω)
    (hF : ∃ a b, P1.windowMeeting (((k + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((k + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((k + 1 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 0 k) (k + 1) ω - Recipes.Primary.heightRadius I)
        ((((k + 1 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 0 k) (k + 1) ω + Recipes.Primary.heightRadius I)
        (baselineRoad I o ω, Links.wall I (transitionKey I o 0 k) (k + 1) ω) a b)
    (hE : ∃ a b, P1.windowMeeting (((k + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((k + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((k + 63 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 0 k) (k + 63) ω - Recipes.Primary.heightRadius I)
        ((((k + 63 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 0 k) (k + 63) ω + Recipes.Primary.heightRadius I)
        (spareRoad I o ω, Links.wall I (transitionKey I o 0 k) (k + 63) ω) a b)
    (hk : Closure.Output.incomingTest hPF hp hMoment hμ I o ω k) :
    Deterministic.Replacement.arrivalCost
        ((Closure.Output.pieces hPF hp hMoment hμ I o ω).incoming k hk) I.f.h (World.weights ω)
        (P2.interpolatedGauge I.f.h (World.weights ω) (spareRoad I o ω)
          (fun m => spareGauge hPF hp hMoment hμ I o m ω))
        (Closure.Improvement.cutGauge hPF hp hMoment hμ I o k ω) =
      I.β * transition hPF hp hMoment hμ I o 0 k ω := by
  obtain ⟨q, hq, hok⟩ :=
    (PilotOutput.incomingArrival_isSome_iff hPF hp hMoment hμ I o k ω).mp hk.2
  obtain ⟨hq1, hqd, hqc⟩ := incomingRoute_spec hPF hp hMoment hμ I o k ω hU1 hWs hR hF hE hq
  have hA : (Closure.Output.pieces hPF hp hMoment hμ I o ω).incoming k hk =
      ⟨q.1, q.2.walk.copy hok.1 hok.2.1, hok.2.2⟩ :=
    Option.get_of_eq_some hk.2 (PilotOutput.incomingArrival_eq hPF hp hMoment hμ I o k ω hq hok)
  rw [hA]
  -- the original weights are the transition environment on the route and on the spare road
  have hWq : (walkCost (World.weights ω) q.2.walk : ℝ) =
      walkCost (transitionEnvironment I o 0 k ω) q.2.walk := by
    rw [Deterministic.Slots.walkCost_congr _
      (fun d hd => (World.environment_retained _ _ ω (hqd d hd)).symm)]
    rfl
  have hspare : ∀ j : ℤ, World.weights ω (edgeAt (spareRoad I o ω) j) =
      transitionEnvironment I o 0 k ω (edgeAt (spareRoad I o ω) j) := by
    intro j
    have h0 := spare_transPoint I o _ hSp (j : ℝ)
    have h1 := spare_transPoint I o _ hSp ((j + 1 : ℤ) : ℝ)
    rw [P1.walkPoint_int] at h0 h1
    exact (World.environment_retained _ _ ω
      (retained_of_transPoint I o 0 k _ _ ((spareRoad I o ω).2.1 j) h0 h1)).symm
  have hq0 : (q.1 : ℝ) ≤ cutParameter (spareRoad I o ω)
      ((k + Deterministic.Slots.transitionLength : ℤ) : ℝ) := hok.2.2
  have hraw : P2.rawOccurrenceCost I.f.h (World.weights ω) (spareRoad I o ω) (q.1 : ℝ)
      (cutParameter (spareRoad I o ω) ((k + Deterministic.Slots.transitionLength : ℤ) : ℝ)) =
      P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 0 k ω) (spareRoad I o ω) (q.1 : ℝ)
      (cutParameter (spareRoad I o ω) ((k + Deterministic.Slots.transitionLength : ℤ) : ℝ)) :=
    rawOccurrenceCost_env_congr I.f.h (spareRoad I o ω)
      (K₀ := q.1) (K₁ := ⌈cutParameter (spareRoad I o ω)
        ((k + Deterministic.Slots.transitionLength : ℤ) : ℝ)⌉)
      (fun j _ _ => hspare j) le_rfl (hq0.trans (Int.le_ceil _)) hq0 (Int.le_ceil _)
  have hh : I.f.h (toPlane q.2.finish - toPlane q.2.start) =
      I.f.h (toPlane ((spareRoad I o ω).1.1 q.1) -
        toPlane (Closure.Output.primaryVertex I o k ω).val) := by
    rw [hok.1, hok.2.1]
  have hsi : siCost I.f.h (transitionEnvironment I o 0 k ω) q.2 =
      (walkCost (transitionEnvironment I o 0 k ω) q.2.walk : ℝ) -
        I.f.h (toPlane ((spareRoad I o ω).1.1 q.1) -
          toPlane (Closure.Output.primaryVertex I o k ω).val) := by
    unfold siCost
    rw [hh]
  -- the cut of I6
  have D : PrimaryMeetings (baselineRoad I o ω) (Closure.Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Closure.Output.offsets I o ω) := ⟨hcut⟩
  have htc : (cutPair I o k ω).1 = Closure.Output.totalCut I o k ω := by
    rw [show cutPair I o k ω = D.pair k from dite_eq_left (hcut k)]
    exact (D.totalPrimaryVertex_eq k).1.symm
  have hβ := (beta_pos I).ne'
  dsimp only [Closure.Output.pieces]
  simp only [Deterministic.Replacement.arrivalCost, Deterministic.Replacement.correctedPathCost,
    Deterministic.Replacement.walkCost_copy_eq]
  rw [hWq, hraw, P2.interpolatedGauge_cut]
  unfold transition
  rw [ite_eq_left rfl, mul_div_cancel₀ _ hβ]
  unfold incomingRaw
  rw [htc, ← hq1]
  have hsc : spareCut I o (k + 64) ω = cutParameter (spareRoad I o ω)
      ((k + Deterministic.Slots.transitionLength : ℤ) : ℝ) := rfl
  have hsg : spareGauge hPF hp hMoment hμ I o (k + 64) ω =
      spareGauge hPF hp hMoment hμ I o (k + Deterministic.Slots.transitionLength) ω := rfl
  rw [hsc, hsg]
  linarith [hqc, hsi]

include hPF in
/-- Tracking of every wall of every transition world around `J A' + (θ_J + i s) B`. -/
theorem ae_transitionWall_tracking (I : Run P p S) (hI : Side I) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ (side : Fin 2) (i J : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (transitionWall I o side i J ω) u -
          ((J : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
            (wallHeight I (transitionKey I o side i) J ω + i * (I.plan.g.s : ℝ)) •
              Roads.directionB (Recipes.Primary.geometry I o) +
            (transitionWall I o side i J ω).1.2 u •
              Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000 := by
  have h := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  rw [ae_all_iff]
  intro side
  rw [ae_all_iff]
  intro i
  filter_upwards [PilotPrimary.ae_wall_tracking I hPF o
    (if side = 0 then WorldKind.incoming else WorldKind.outgoing) (i • I.periods o) h]
    with ω hW J u
  have hk : transitionKey I o side i = Gauges.worldKey
      (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o (i • I.periods o) :=
    PilotPrimary.transitionKey_eq I o side i
  have hh := PilotPrimary.wallHeight_eq I
    (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o i J h ω
  have e : wallHeight I (transitionKey I o side i) J ω + i * (I.plan.g.s : ℝ) =
      (J : ℝ) * Recipes.Primary.slope I +
        ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey
          (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o (i • I.periods o))
          J) ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) := by
    rw [hk, hh]
    change _ - (i : ℝ) * (I.plan.g.s : ℝ) + _ = _
    ring
  rw [e]
  change ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (Links.wall I (transitionKey I o side i) J ω) u - _)‖ ≤ _
  rw [hk]
  exact hW J u

/-- **Almost surely every successful incoming transition costs `β C⁻`.** -/
theorem ae_arrivalCost_eq (I : Run P p S) (hI : Side I) (o : Fin 2)
    (hU1 : ∀ᵐ ω ∂I.Q F, ∀ w j row,
      ((∃ o : Fin 2, ∃ i : ℤ, w = primaryKey o ∧ j = i ∧ row = Recipes.Primary.primaryRow I i) ∨
        ∃ o side : Fin 2, ∃ i : ℤ, ∃ t : Fin 62, w = transitionKey I o side i ∧
          j = transitionStart side i + 1 + (t : ℕ) ∧
          row = Closure.Improvement.transitionRow I side i j) →
      ∃ κ, Closure.Output.selectedCode hPF hp hMoment hμ I w j row ω = some κ ∧
        Closure.Output.vertexCost hPF hp hMoment hμ I w j row ω κ =
          (phasedInfimum hPF hp hMoment hμ I w j row ω).toReal)
    (hcut : ∀ᵐ ω ∂I.Q F, ∀ i, CutHit I o i ω)
    (htr : ∀ᵐ ω ∂I.Q F, ∀ k : ℤ,
      (∃ a b, P1.windowMeeting (((k + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((k + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((k + 1 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 0 k) (k + 1) ω - Recipes.Primary.heightRadius I)
        ((((k + 1 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 0 k) (k + 1) ω + Recipes.Primary.heightRadius I)
        (baselineRoad I o ω, Links.wall I (transitionKey I o 0 k) (k + 1) ω) a b) ∧
      (∃ a b, P1.windowMeeting (((k + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((k + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((k + 63 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 0 k) (k + 63) ω - Recipes.Primary.heightRadius I)
        ((((k + 63 - k : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 0 k) (k + 63) ω + Recipes.Primary.heightRadius I)
        (spareRoad I o ω, Links.wall I (transitionKey I o 0 k) (k + 63) ω) a b)) :
    ∀ᵐ ω ∂I.Q F, ∀ k (hk : Closure.Output.incomingTest hPF hp hMoment hμ I o ω k),
      Deterministic.Replacement.arrivalCost
          ((Closure.Output.pieces hPF hp hMoment hμ I o ω).incoming k hk) I.f.h (World.weights ω)
          (P2.interpolatedGauge I.f.h (World.weights ω) (spareRoad I o ω)
            (fun m => spareGauge hPF hp hMoment hμ I o m ω))
          (Closure.Improvement.cutGauge hPF hp hMoment hμ I o k ω) =
        I.β * transition hPF hp hMoment hμ I o 0 k ω := by
  filter_upwards [hU1, hcut, htr, PilotPrimary.ae_baseline_tracking I hPF o,
    PilotPrimary.ae_spare_tracking I hPF hI o, ae_transitionWall_tracking hPF I hI o]
    with ω hL hc hT hR hSp hW k hk
  have hsel : ∀ J, k + 1 ≤ J → J ≤ k + 62 → ∃ κ,
      Closure.Output.selectedCode hPF hp hMoment hμ I (transitionKey I o 0 k) J
          (Closure.Improvement.transitionRow I 0 k J) ω = some κ ∧
        Closure.Output.vertexCost hPF hp hMoment hμ I (transitionKey I o 0 k) J
          (Closure.Improvement.transitionRow I 0 k J) ω κ =
          transitionLink hPF hp hMoment hμ I o 0 k J ω := by
    intro J h1 h2
    have ht : (J - (transitionStart 0 k + 1)).toNat < 62 := by rw [transitionStart_zero]; omega
    have h0 := Int.toNat_of_nonneg
      (show (0 : ℤ) ≤ J - (transitionStart 0 k + 1) by rw [transitionStart_zero]; omega)
    exact hL (transitionKey I o 0 k) J (Closure.Improvement.transitionRow I 0 k J)
      (Or.inr ⟨o, 0, k, ⟨_, ht⟩, rfl, by dsimp only; omega, rfl⟩)
  exact arrivalCost_eq hPF hp hMoment hμ I o ω k hsel
    (sloped_wall_tracking (Recipes.Primary.geometry I o) (fun J => transitionWall I o 0 k J ω)
      (I.n : ℝ) (Recipes.Primary.slope I / 1000)
      (fun J => wallHeight I (transitionKey I o 0 k) J ω + k * (I.plan.g.s : ℝ)) (hW 0 k))
    hR hSp hc (hT k).1 (hT k).2 hk

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
