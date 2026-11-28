/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Measurability
import AhlbergHoffman.Strict.Roads.Tracking
import Mathlib.MeasureTheory.Function.Floor

/-! # Integrability for every actual world anchor

An intermediate result for `H2`.
The occurrence code is clamped into one marked period. Tracking therefore
puts its two incident vertices in a deterministic finite box, independently
of that code. No enumeration of labels and no local calibration assumption
is used. All events and random functions below are on the common world.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator

open AhlbergHoffman.Strict.R415.Integrator P1 Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The occurrence clamp keeps every label in its stated closed clock period. -/
theorem anchor_clock_bounds (I : Run P p S) (l : I.Λ) (ω : I.Ω) :
    (l.2.2.1 : ℝ) ≤ (Gauges.road I (labelWorld l) l.2.1 ω).1.2
      (Gauges.anchorParameter I l ω) ∧
    (Gauges.road I (labelWorld l) l.2.1 ω).1.2
      (Gauges.anchorParameter I l ω) ≤ (l.2.2.1 : ℝ) + 1 := by
  let R := Gauges.road I (labelWorld l) l.2.1 ω
  have hab : cutParameter R (l.2.2.1 : ℝ) ≤ cutParameter R ((l.2.2.1 : ℝ) + 1) :=
    monotone_cutParameter R (by linarith)
  have ha : cutParameter R (l.2.2.1 : ℝ) ≤ Gauges.anchorParameter I l ω := le_max_left _ _
  have hb : Gauges.anchorParameter I l ω ≤ cutParameter R ((l.2.2.1 : ℝ) + 1) :=
    max_le hab (min_le_right _ _)
  exact ⟨by simpa only [P1.clock_cutParameter] using P1.clock_monotone R ha,
    by simpa only [P1.clock_cutParameter] using P1.clock_monotone R hb⟩

/-- Transfer the input road's simultaneous tracking event through a fixed
world input projection; translating a road translates its tracking origin. -/
theorem ae_world_road_tracking (hPF : IsIIDWeights P F)
    {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {v : Plane} {radius : ℝ}
    (I : Run P p S) (R : AdmissibleRoad P n frame v radius I.U)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) :
    ∀ᵐ ω ∂I.Q F, ∀ u : ℝ,
      ‖frame ((1 / (n : ℝ)) • (walkPoint (World.road R T w r z ω) u - toPlane z) -
        (World.road R T w r z ω).1.2 u • v)‖ ≤ radius := by
  let := I.U.sampleMeasurable
  have h := (World.measurePreserving_translated_input (U := I.U) hPF T w r z).quasiMeasurePreserving.ae R.tracking
  filter_upwards [h] with ω hω
  intro u
  simpa only [World.road, P1.walkPoint_translate, add_sub_cancel_right,
    P1.translateRoad_clock] using hω u

def copyDirection (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) : Plane :=
  if Gauges.copyOrientation I r = 0 then Roads.directionA I.plan.g else Roads.directionB I.plan.g

theorem ae_roadAtPhase_tracking (hPF : IsIIDWeights P F) (I : Run P p S)
    (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, ∀ u : ℝ,
      ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
        (walkPoint (Gauges.roadAtPhase I w r a ω) u -
          toPlane (Gauges.nominalOrigin I r + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a)) -
        (Gauges.roadAtPhase I w r a ω).1.2 u • copyDirection I r)‖ ≤ (I.plan.g.s : ℝ) / 1000 := by
  cases hr : r.2 with
  | inl q =>
    simpa only [Gauges.roadAtPhase, hr, copyDirection, Gauges.copyOrientation, ite_true] using
      ae_world_road_tracking hPF I I.roads.2.1 _ (Gauges.inputWorld I w r)
        (Gauges.seedCopy I r _) _
  | inr q =>
    simpa only [Gauges.roadAtPhase, hr, copyDirection, Gauges.copyOrientation,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false] using
      ae_world_road_tracking hPF I I.roads.2.2 _ (Gauges.inputWorld I w r)
        (Gauges.seedCopy I r _) _

theorem ae_road_tracking (hPF : IsIIDWeights P F) (I : Run P p S)
    (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize) :
    ∀ᵐ ω ∂I.Q F, ∀ u : ℝ,
      ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
        (walkPoint (Gauges.road I w r ω) u - toPlane (Gauges.displacement I r ω)) -
        (Gauges.road I w r ω).1.2 u • copyDirection I r)‖ ≤ (I.plan.g.s : ℝ) / 1000 := by
  have h := ae_all_iff.mpr (ae_roadAtPhase_tracking hPF I w r)
  filter_upwards [h] with ω hω
  exact hω (Gauges.phase I r ω)

/-- Every label has a deterministic finite set containing its incident vertices.
The bound can depend on its period and copy, but not on the random sample. -/
theorem exists_ae_anchor_vertices_mem_box (hPF : IsIIDWeights P F) (I : Run P p S) (l : I.Λ) :
    ∃ N : ℕ, ∀ᵐ ω ∂I.Q F,
      (Gauges.road I (labelWorld l) l.2.1 ω).1.1 ⌊Gauges.anchorParameter I l ω⌋ ∈ Calibration.vertexBox N ∧
      (Gauges.road I (labelWorld l) l.2.1 ω).1.1 (⌊Gauges.anchorParameter I l ω⌋ + 1) ∈ Calibration.vertexBox N := by
  let D := ∑ a : Fin (I.plan.phaseSize : ℕ),
    ‖toPlane (Gauges.nominalOrigin I l.2.1 + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l.2.1)) a)‖
  let C := (I.n : ℝ) * (‖I.plan.g.frame.symm.toContinuousLinearMap‖ * |(I.plan.g.s : ℝ) / 1000| +
    (|(l.2.2.1 : ℝ)| + 1) * ‖copyDirection I l.2.1‖) + D + 1
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine ⟨N, ?_⟩
  filter_upwards [ae_road_tracking hPF I (labelWorld l) l.2.1] with ω hω
  let R := Gauges.road I (labelWorld l) l.2.1 ω
  let u := Gauges.anchorParameter I l ω
  have ht : |R.1.2 u| ≤ |(l.2.2.1 : ℝ)| + 1 := by
    have hb := anchor_clock_bounds I l ω
    exact abs_le.mpr ⟨by linarith only [hb.1, neg_abs_le (l.2.2.1 : ℝ)],
      by linarith only [hb.2, le_abs_self (l.2.2.1 : ℝ)]⟩
  have hd : ‖toPlane (Gauges.displacement I l.2.1 ω)‖ ≤ D := by
    change ‖toPlane (Gauges.nominalOrigin I l.2.1 + Gauges.offsetVector I
      (I.periods (Gauges.copyOrientation I l.2.1)) (Gauges.phase I l.2.1 ω))‖ ≤
      ∑ a : Fin (I.plan.phaseSize : ℕ), ‖toPlane (Gauges.nominalOrigin I l.2.1 +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l.2.1)) a)‖
    apply Finset.single_le_sum (f := fun a : Fin (I.plan.phaseSize : ℕ) =>
      ‖toPlane (Gauges.nominalOrigin I l.2.1 +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l.2.1)) a)‖)
    · intro a _; exact norm_nonneg _
    · exact Finset.mem_univ _
  have hx := Roads.norm_le_of_tracking I.plan.g.frame (copyDirection I l.2.1)
    ((I.plan.g.s : ℝ) / 1000) (R.1.2 u) (hω u)
  have hpoint : ‖walkPoint R u‖ ≤ C - 1 := by
    calc
      _ ≤ ‖walkPoint R u - toPlane (Gauges.displacement I l.2.1 ω)‖ +
          ‖toPlane (Gauges.displacement I l.2.1 ω)‖ := norm_le_norm_sub_add _ _
      _ ≤ (I.n : ℝ) * (‖I.plan.g.frame.symm.toContinuousLinearMap‖ * |(I.plan.g.s : ℝ) / 1000| +
          (|(l.2.2.1 : ℝ)| + 1) * ‖copyDirection I l.2.1‖) + D :=
        add_le_add (hx.trans (mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) _) (by positivity))) hd
      _ = C - 1 := by dsimp only [C]; ring
  have he := Roads.endpoint_norm_le_of_mem_segment (R.2.1 _) (walkPoint_mem_segment R u)
  exact ⟨Roads.mem_vertexBox_of_norm_le (he.1.trans (by linarith only [hpoint, hN])),
    Roads.mem_vertexBox_of_norm_le (he.2.trans (by linarith only [hpoint, hN]))⟩

theorem measurePreserving_environment (hPF : IsIIDWeights P F) (I : Run P p S) (w : WorldKey) :
    MeasurePreserving (Gauges.environment I w) (I.Q F) P := by
  refine ⟨World.measurable_environment _ _, ?_⟩
  exact (World.map_environment F (Gauges.retained I w) w).trans (World.iid_eq_product hPF).symm

section Calibration

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- A randomly chosen vertex in a deterministic finite set has integrable
centered calibration. The calibration is not assumed spatially local. -/
theorem integrable_vertexPotential_finite (I : Run P p S) (w : WorldKey)
    (V : Finset (ℤ × ℤ)) (Y : I.Ω → ℤ × ℤ) (hY : Measurable Y)
    (hV : ∀ᵐ ω ∂I.Q F, Y ω ∈ V) :
    Integrable (fun ω => Gauges.calibration hPF hp hMoment hμ I.f (Gauges.environment I w ω) 0 (Y ω) -
      I.f.h (toPlane (Y ω))) (I.Q F) := by
  let f (z : ℤ × ℤ) (ω : I.Ω) :=
    Gauges.calibration hPF hp hMoment hμ I.f (Gauges.environment I w ω) 0 z - I.f.h (toPlane z)
  have hB := Gauges.calibration_spec hPF hp hMoment hμ I.f
  have hm := measurePreserving_environment hPF I w
  have hi (z : ℤ × ℤ) : Integrable (f z) (I.Q F) :=
    (hm.integrable_comp_of_integrable (hB.integrable 0 z)).sub (integrable_const _)
  have hf (z : ℤ × ℤ) : Measurable (f z) :=
    ((hB.measurable 0 z).comp hm.measurable).sub_const _
  have hsum : Integrable (fun ω => ∑ z ∈ V, |f z ω|) (I.Q F) :=
    integrable_finsetSum _ (fun z _ => (hi z).abs)
  apply hsum.mono' (measurable_diagonal f hf Y hY).aestronglyMeasurable
  filter_upwards [hV] with ω hω
  simpa only [Real.norm_eq_abs] using
    Finset.single_le_sum (fun z _ => abs_nonneg (f z ω)) hω

/-- H2's integrability clause holds for EVERY label of the single fixed
class, without side conditions or an inventory of registered labels. -/
theorem integrable_potential (I : Run P p S) (l : I.Λ) :
    Integrable (Gauges.potential hPF hp hMoment hμ I l) (I.Q F) := by
  obtain ⟨N, hN⟩ := exists_ae_anchor_vertices_mem_box hPF I l
  let R := Gauges.road I (labelWorld l) l.2.1
  let u := Gauges.anchorParameter I l
  let θ : I.Ω → ℝ := fun ω => u ω - (⌊u ω⌋ : ℤ)
  have hR : Measurable (fun ω => (R ω).1) :=
    (P1.measurable_road_rule_iff _).mp (measurable_road I (labelWorld l) l.2.1)
  have hu := measurable_anchorParameter I l
  have hf := Int.measurable_floor.comp hu
  have hθ : Measurable θ := hu.sub ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp hf)
  have ht0 (ω : I.Ω) : 0 ≤ θ ω := occurrenceFraction_nonneg _
  have ht1 (ω : I.Ω) : θ ω ≤ 1 := occurrenceFraction_le_one _
  have h0 := integrable_vertexPotential_finite hPF hp hMoment hμ I (labelWorld l)
    (Calibration.vertexBox N) (fun ω => (R ω).1.1 ⌊u ω⌋)
    (measurable_walkVertex hR hf) (hN.mono (fun _ h => h.1))
  have h1 := integrable_vertexPotential_finite hPF hp hMoment hμ I (labelWorld l)
    (Calibration.vertexBox N) (fun ω => (R ω).1.1 (⌊u ω⌋ + 1))
    (measurable_walkVertex hR (hf.add_const 1)) (hN.mono (fun _ h => h.2))
  have ha := h0.bdd_mul (measurable_const.sub hθ).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω => show ‖1 - θ ω‖ ≤ (1 : ℝ) by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (ht1 ω))]
      linarith only [ht0 ω]))
  have hb := h1.bdd_mul hθ.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω => show ‖θ ω‖ ≤ (1 : ℝ) by
      rw [Real.norm_eq_abs, abs_of_nonneg (ht0 ω)]; exact ht1 ω))
  apply (ha.add hb).congr
  filter_upwards [] with ω
  simp only [Gauges.potential, Gauges.anchor]
  rw [graphPotential_walkPointGraph]
  simp only [occurrencePotential, interpolateSequence, walkPointGraph, walkPoint,
    map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
  dsimp only [R, u, θ, Pi.sub_apply]
  ring

/-- The explicit product version agrees a.e. with the conditional formula.
The same function is used by every gauge consumer, including fixed phase
locality; this theorem is only the analytic formula junction. -/
theorem gauge_ae_projectedGauge (I : Run P p S) (l : I.Λ) :
    Gauges.gauge hPF hp hMoment hμ I l =ᵐ[I.Q F]
      Gauges.projectedGauge hPF hp hMoment hμ I l := by
  let V := Gauges.potential hPF hp hMoment hμ I
  let Φ := Fields.phaseCoordinates (I := I)
  let R := 8 * I.plan.H + 20
  have hproj (A : Set I.Coord) (f : I.Ω → ℝ) (hfm : Measurable f) (hfi : Integrable f (I.Q F)) :
      Access.signedKernel (I.Q F) A f =ᵐ[I.Q F] (I.Q F)[f | World.observation A] :=
    Access.signedKernel_ae_condExp (World.coordinateLaw I.U I.periods I.plan.phaseSize F) A hfm hfi
  have ht (a : Fin (I.plan.phaseSize : ℕ)) :
      let z := Gauges.registration I a l
      let A := {i | Gauges.cell I (labelWorld l) a i ∈ Fields.square R z}
      let Δ := fun ω => V l ω -
        V (Gauges.reference I (labelWorld l) a (z + (4 * (R : ℤ), 4 * (R : ℤ)))) ω
      (fun ω => Access.signedKernel (I.Q F) Φ (V l) ω +
        Access.signedKernel (I.Q F) (A ∪ Φ) Δ ω - Access.signedKernel (I.Q F) Φ Δ ω) =ᵐ[I.Q F]
      (fun ω => (I.Q F)[V l | Fields.phaseSigma (I := I)] ω +
        (I.Q F)[Δ | World.observation A ⊔ Fields.phaseSigma (I := I)] ω -
        (I.Q F)[Δ | Fields.phaseSigma (I := I)] ω) := by
    dsimp only
    have hv := hproj Φ (V l) (measurable_potential hPF hp hMoment hμ I l)
      (integrable_potential hPF hp hMoment hμ I l)
    let k := Gauges.reference I (labelWorld l) a (Gauges.registration I a l +
      (4 * (R : ℤ), 4 * (R : ℤ)))
    have hi := (integrable_potential hPF hp hMoment hμ I l).sub
      (integrable_potential hPF hp hMoment hμ I k)
    have hm := (measurable_potential hPF hp hMoment hμ I l).sub
      (measurable_potential hPF hp hMoment hμ I k)
    have hd := hproj ({i | Gauges.cell I (labelWorld l) a i ∈
      Fields.square R (Gauges.registration I a l)} ∪ Φ) _ hm hi
    have hd' := hproj Φ _ hm hi
    have hobs (A : Set I.Coord) : World.observation (A ∪ Φ) =
        World.observation A ⊔ Fields.phaseSigma (I := I) :=
      Access.coordinateObservation_union A Φ
    rw [hobs] at hd
    filter_upwards [hv, hd, hd'] with ω hv hd hd'
    exact congrArg₂ (fun b c : ℝ => b - c) (congrArg₂ (· + ·) hv hd) hd'
  filter_upwards [ae_all_iff.mpr ht] with ω hω
  change (∑ a : Fin (I.plan.phaseSize : ℕ), _) / _ = (∑ a : Fin (I.plan.phaseSize : ℕ), _) / _
  congr 1
  exact Finset.sum_congr rfl fun a _ => hω a

/-- The conditional formula is integrable, before choosing local versions. -/
theorem integrable_projectedGauge (I : Run P p S) (l : I.Λ) :
    Integrable (Gauges.projectedGauge hPF hp hMoment hμ I l) (I.Q F) := by
  unfold Gauges.projectedGauge
  apply Integrable.div_const
  apply integrable_finsetSum
  intro a _
  exact (integrable_condExp.add integrable_condExp).sub integrable_condExp

/-- Every actual product-version gauge is integrable on the same world. -/
theorem integrable_gauge (I : Run P p S) (l : I.Λ) :
    Integrable (Gauges.gauge hPF hp hMoment hμ I l) (I.Q F) :=
  (integrable_projectedGauge hPF hp hMoment hμ I l).congr
    (gauge_ae_projectedGauge hPF hp hMoment hμ I l).symm

end Calibration
end AhlbergHoffman.Strict.R415.Recipes.Integrator
