/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.CenterGauges
public import AhlbergHoffman.Strict.R415.Recipes.Primary.Measurable
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Integrability
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.Floor

/-! # Moments of a tracking road family at bounded clocks

For a measurable family of roads with integrable complete period costs that almost surely tracks its
nominal line from displacements of bounded norm, every quantity read at parameters of bounded clock
is integrable: linear forms of walk points (`integrable_form_of_clock_bound`), raw occurrence costs
(`integrable_rawCost_of_clock_bounds`), interpolated gauges of an integrable marked family
(`integrable_interpolatedGauge_of_clock_bound`) and calibration potentials
(`integrable_occurrencePotential_of_clock_bound`). These are the qualitative bounds of
`LinkCoding.CenterGauges` for an arbitrary road family; almost-sure clock bounds reduce to sure ones
by changing the parameter on a null set (`exists_clamp`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

section Generic

variable (I : Run P p S) {R : I.Ω → ParametrizedWalk} {E : I.Ω → Config} {Z : I.Ω → ℤ × ℤ}
  {dir : Plane} {ρ D : ℝ}

theorem norm_walkPoint_le_of_track (hZ : ∀ ω, ‖toPlane (Z ω)‖ ≤ D) (ω : I.Ω)
    (htr : ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (R ω) u - toPlane (Z ω)) -
      (R ω).1.2 u • dir)‖ ≤ ρ) {u : ℝ} {M : ℝ} (hu : |(R ω).1.2 u| ≤ M) :
    ‖walkPoint (R ω) u‖ ≤
      (I.n : ℝ) * (‖I.plan.g.frame.symm.toContinuousLinearMap‖ * |ρ| + M * ‖dir‖) + D := by
  have hx := Roads.norm_le_of_tracking I.plan.g.frame dir ρ ((R ω).1.2 u) (htr u)
  calc ‖walkPoint (R ω) u‖ ≤ ‖walkPoint (R ω) u - toPlane (Z ω)‖ + ‖toPlane (Z ω)‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add (hx.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (norm_nonneg _))) (by positivity))) (hZ ω)

/-- **Linear forms of walk points at bounded clocks are integrable.** -/
theorem integrable_form_of_clock_bound (hRm : Measurable R) (hZ : ∀ ω, ‖toPlane (Z ω)‖ ≤ D)
    (htr : ∀ᵐ ω ∂I.Q F, ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (R ω) u - toPlane (Z ω)) -
      (R ω).1.2 u • dir)‖ ≤ ρ)
    (h : Plane →L[ℝ] ℝ) {u : I.Ω → ℝ} (hu : Measurable u) (M : ℕ)
    (hb : ∀ ω, |(R ω).1.2 (u ω)| ≤ (M : ℝ)) :
    Integrable (fun ω => h (walkPoint (R ω) (u ω))) (I.Q F) := by
  have hm := Primary.measurable_form_walkPoint h hRm hu
  apply (integrable_const (‖h‖ * ((I.n : ℝ) * (‖I.plan.g.frame.symm.toContinuousLinearMap‖ * |ρ| +
    (M : ℝ) * ‖dir‖) + D))).mono' hm.aestronglyMeasurable
  filter_upwards [htr] with ω hω
  exact (h.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_walkPoint_le_of_track I hZ ω hω (hb ω)) (norm_nonneg _))

/-- **Raw occurrence costs between parameters of bounded clock are integrable.** -/
theorem integrable_rawCost_of_clock_bounds (hRm : Measurable R) (hEm : Measurable E)
    (hper : ∀ i, Integrable (fun ω => roadPeriodCost (E ω) (R ω) i) (I.Q F))
    (hZ : ∀ ω, ‖toPlane (Z ω)‖ ≤ D)
    (htr : ∀ᵐ ω ∂I.Q F, ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (R ω) u - toPlane (Z ω)) -
      (R ω).1.2 u • dir)‖ ≤ ρ)
    (h : Plane →L[ℝ] ℝ) {u v : I.Ω → ℝ} (hu : Measurable u) (hv : Measurable v) (M : ℕ)
    (hub : ∀ ω, |(R ω).1.2 (u ω)| ≤ (M : ℝ)) (hvb : ∀ ω, |(R ω).1.2 (v ω)| ≤ (M : ℝ)) :
    Integrable (fun ω => P2.rawOccurrenceCost h (E ω) (R ω) (u ω) (v ω)) (I.Q F) := by
  have hcost : Integrable (fun ω => ∑ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      roadPeriodCost (E ω) (R ω) i) (I.Q F) :=
    integrable_finsetSum _ (fun i _ => hper i)
  have hprimitive : Integrable (fun ω => physicalPrimitive (E ω) (R ω) (v ω) -
      physicalPrimitive (E ω) (R ω) (u ω)) (I.Q F) := by
    have hm := Primary.measurable_rawOccurrenceCost (0 : Plane →L[ℝ] ℝ) hEm hRm hu hv
    have hm' : Measurable (fun ω => physicalPrimitive (E ω) (R ω) (v ω) -
        physicalPrimitive (E ω) (R ω) (u ω)) := by
      simpa only [P2.rawOccurrenceCost, P2.signedOccurrencePrimitive,
        zero_apply, sub_zero, physicalPrimitive] using hm
    apply hcost.mono' hm'.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs] using
        abs_primitive_sub_le_periodCosts (E ω) (R ω) M (u ω) (v ω) (hub ω) (hvb ω)
  have hi := (hprimitive.sub (integrable_form_of_clock_bound I hRm hZ htr h hv M hvb)).add
    (integrable_form_of_clock_bound I hRm hZ htr h hu M hub)
  apply hi.congr
  filter_upwards [] with ω
  simp only [P2.rawOccurrenceCost, P2.signedOccurrencePrimitive, physicalPrimitive,
    Pi.add_apply, Pi.sub_apply]
  ring

/-- **Interpolated gauges of an integrable marked family at a parameter of bounded clock are
integrable.** -/
theorem integrable_interpolatedGauge_of_clock_bound (hRm : Measurable R) (hEm : Measurable E)
    (hper : ∀ i, Integrable (fun ω => roadPeriodCost (E ω) (R ω) i) (I.Q F))
    (hZ : ∀ ω, ‖toPlane (Z ω)‖ ≤ D)
    (htr : ∀ᵐ ω ∂I.Q F, ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (R ω) u - toPlane (Z ω)) -
      (R ω).1.2 u • dir)‖ ≤ ρ)
    (h : Plane →L[ℝ] ℝ) (g : ℤ → I.Ω → ℝ) (hg : ∀ k, Measurable (g k))
    (hgi : ∀ k, Integrable (g k) (I.Q F)) {u : I.Ω → ℝ} (hu : Measurable u) (M : ℕ)
    (hub : ∀ ω, |(R ω).1.2 (u ω)| ≤ (M : ℝ)) :
    Integrable (fun ω => P2.interpolatedGauge h (E ω) (R ω) (fun k => g k ω) (u ω)) (I.Q F) := by
  let k (ω : I.Ω) : ℤ := ⌊(R ω).1.2 (u ω)⌋
  have hk : Measurable k := Int.measurable_floor.comp (Primary.measurable_clock hRm hu)
  have hkval : Measurable (fun ω => (k ω : ℝ)) :=
    (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hk
  have hkbound (ω : I.Ω) : |(k ω : ℝ)| ≤ ((M + 2 : ℕ) : ℝ) := by
    have h0 := Int.floor_le ((R ω).1.2 (u ω))
    have h1 := Int.lt_floor_add_one ((R ω).1.2 (u ω))
    have hb := abs_le.mp (hub ω)
    dsimp only [k]
    push_cast
    exact abs_le.mpr ⟨by linarith only [h1, hb.1], by linarith only [h0, hb.2]⟩
  have hksucc (ω : I.Ω) : |((k ω : ℝ) + 1)| ≤ ((M + 2 : ℕ) : ℝ) := by
    have h0 := Int.floor_le ((R ω).1.2 (u ω))
    have h1 := Int.lt_floor_add_one ((R ω).1.2 (u ω))
    have hb := abs_le.mp (hub ω)
    dsimp only [k]
    push_cast
    exact abs_le.mpr ⟨by linarith only [h1, hb.1], by linarith only [h0, hb.2]⟩
  let V : Finset ℤ := Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1)
  have hkV (ω : I.Ω) : k ω ∈ V := by
    have h0 := Int.floor_le ((R ω).1.2 (u ω))
    have h1 := Int.lt_floor_add_one ((R ω).1.2 (u ω))
    have hb := abs_le.mp (hub ω)
    simp only [V, Finset.mem_Icc]
    constructor
    · exact_mod_cast (show -(M : ℝ) - 1 ≤ (k ω : ℝ) by linarith only [h1, hb.1])
    · exact_mod_cast (show (k ω : ℝ) ≤ (M : ℝ) + 1 by linarith only [h0, hb.2])
  have hgm (shift : ℤ) : Integrable (fun ω => g (k ω + shift) ω) (I.Q F) :=
    integrable_finite_selection (I.Q F) (fun a : V => g (a.val + shift))
      (fun a => hg (a.val + shift)) (fun a => hgi (a.val + shift))
      (fun ω => ⟨k ω, hkV ω⟩) (hk.subtype_mk)
  have hg0 : Integrable (fun ω => g (k ω) ω) (I.Q F) := by simpa only [add_zero] using hgm 0
  have hg1 := hgm 1
  let a (ω : I.Ω) := cutParameter (R ω) (k ω)
  let b (ω : I.Ω) := cutParameter (R ω) ((k ω : ℝ) + 1)
  have ha : Measurable a := P1.measurable_cutParameter.comp (hRm.prodMk hkval)
  have hb : Measurable b := P1.measurable_cutParameter.comp (hRm.prodMk (hkval.add_const 1))
  have hab (ω : I.Ω) : |(R ω).1.2 (a ω)| ≤ ((M + 2 : ℕ) : ℝ) := by
    rw [P1.clock_cutParameter]
    exact hkbound ω
  have hbb (ω : I.Ω) : |(R ω).1.2 (b ω)| ≤ ((M + 2 : ℕ) : ℝ) := by
    rw [P1.clock_cutParameter]
    exact hksucc ω
  have hu' (ω : I.Ω) : |(R ω).1.2 (u ω)| ≤ ((M + 2 : ℕ) : ℝ) :=
    (hub ω).trans (by exact_mod_cast (show M ≤ M + 2 by omega))
  have hraw := integrable_rawCost_of_clock_bounds I hRm hEm hper hZ htr h ha hu (M + 2) hab hu'
  have hperiod := integrable_rawCost_of_clock_bounds I hRm hEm hper hZ htr h ha hb (M + 2) hab hbb
  have hcoef : Measurable (fun ω => (R ω).1.2 (u ω) - (k ω : ℝ)) :=
    (Primary.measurable_clock hRm hu).sub hkval
  have hproduct := ((hperiod.sub hg1).add hg0).bdd_mul hcoef.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω => show ‖(R ω).1.2 (u ω) - (k ω : ℝ)‖ ≤ (1 : ℝ) by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      have hlt := Int.lt_floor_add_one ((R ω).1.2 (u ω))
      linarith only [hlt]))
  apply ((hg0.add hraw).sub hproduct).congr
  filter_upwards [] with ω
  simp only [P2.interpolatedGauge, P2.gaugeInPeriod, P2.correctedPeriod,
    k, a, b, Pi.add_apply, Pi.sub_apply]

omit [IsProbabilityMeasure F] in
/-- **Changing a parameter on a null set to get a sure clock bound.** -/
theorem exists_clamp (hRm : Measurable R) {u : I.Ω → ℝ} (hu : Measurable u) (M : ℕ)
    (hub : ∀ᵐ ω ∂I.Q F, |(R ω).1.2 (u ω)| ≤ (M : ℝ)) :
    ∃ u' : I.Ω → ℝ, Measurable u' ∧ (∀ ω, |(R ω).1.2 (u' ω)| ≤ (M : ℝ)) ∧ u' =ᵐ[I.Q F] u := by
  have hc := Primary.measurable_clock hRm hu
  have hset : MeasurableSet {ω | |(R ω).1.2 (u ω)| ≤ (M : ℝ)} :=
    measurableSet_le (continuous_abs.measurable.comp hc) measurable_const
  refine ⟨fun ω => if |(R ω).1.2 (u ω)| ≤ (M : ℝ) then u ω else cutParameter (R ω) 0, ?_, ?_, ?_⟩
  · exact Measurable.ite hset hu (P1.measurable_cutParameter.comp (hRm.prodMk measurable_const))
  · intro ω
    by_cases h : |(R ω).1.2 (u ω)| ≤ (M : ℝ)
    · simp only [h, ite_true]
    · simp only [h, ite_false, P1.clock_cutParameter, abs_zero]
      exact Nat.cast_nonneg M
  · filter_upwards [hub] with ω hω
    simp only [hω, ite_true]

theorem integrable_form_of_clock_bound_ae (hRm : Measurable R) (hZ : ∀ ω, ‖toPlane (Z ω)‖ ≤ D)
    (htr : ∀ᵐ ω ∂I.Q F, ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (R ω) u - toPlane (Z ω)) -
      (R ω).1.2 u • dir)‖ ≤ ρ)
    (h : Plane →L[ℝ] ℝ) {u : I.Ω → ℝ} (hu : Measurable u) (M : ℕ)
    (hb : ∀ᵐ ω ∂I.Q F, |(R ω).1.2 (u ω)| ≤ (M : ℝ)) :
    Integrable (fun ω => h (walkPoint (R ω) (u ω))) (I.Q F) := by
  obtain ⟨u', hu'm, hu'b, hu'e⟩ := exists_clamp I hRm hu M hb
  refine (integrable_form_of_clock_bound I hRm hZ htr h hu'm M hu'b).congr ?_
  filter_upwards [hu'e] with ω hω
  rw [hω]

theorem integrable_interpolatedGauge_of_clock_bound_ae (hRm : Measurable R) (hEm : Measurable E)
    (hper : ∀ i, Integrable (fun ω => roadPeriodCost (E ω) (R ω) i) (I.Q F))
    (hZ : ∀ ω, ‖toPlane (Z ω)‖ ≤ D)
    (htr : ∀ᵐ ω ∂I.Q F, ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (R ω) u - toPlane (Z ω)) -
      (R ω).1.2 u • dir)‖ ≤ ρ)
    (h : Plane →L[ℝ] ℝ) (g : ℤ → I.Ω → ℝ) (hg : ∀ k, Measurable (g k))
    (hgi : ∀ k, Integrable (g k) (I.Q F)) {u : I.Ω → ℝ} (hu : Measurable u) (M : ℕ)
    (hub : ∀ᵐ ω ∂I.Q F, |(R ω).1.2 (u ω)| ≤ (M : ℝ)) :
    Integrable (fun ω => P2.interpolatedGauge h (E ω) (R ω) (fun k => g k ω) (u ω)) (I.Q F) := by
  obtain ⟨u', hu'm, hu'b, hu'e⟩ := exists_clamp I hRm hu M hub
  refine (integrable_interpolatedGauge_of_clock_bound I hRm hEm hper hZ htr h g hg hgi hu'm M
    hu'b).congr ?_
  filter_upwards [hu'e] with ω hω
  rw [hω]

end Generic

section Calibration

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Calibration potentials at walk points of bounded clock are integrable.** -/
theorem integrable_occurrencePotential_of_clock_bound (I : Run P p S) (w : WorldKey)
    {R : I.Ω → ParametrizedWalk} {Z : I.Ω → ℤ × ℤ} {dir : Plane} {ρ D : ℝ}
    (hRm : Measurable R) (hZ : ∀ ω, ‖toPlane (Z ω)‖ ≤ D)
    (htr : ∀ᵐ ω ∂I.Q F, ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (R ω) u - toPlane (Z ω)) -
      (R ω).1.2 u • dir)‖ ≤ ρ)
    {u : I.Ω → ℝ} (hu : Measurable u) (M : ℕ) (hub : ∀ᵐ ω ∂I.Q F, |(R ω).1.2 (u ω)| ≤ (M : ℝ)) :
    Integrable (fun ω => Roads.occurrencePotential (Gauges.calibration hPF hp hMoment hμ I.f)
      (Gauges.environment I w ω) (R ω) (u ω)) (I.Q F) := by
  let C : ℝ := (I.n : ℝ) * (‖I.plan.g.frame.symm.toContinuousLinearMap‖ * |ρ| + (M : ℝ) * ‖dir‖) + D
  obtain ⟨N, hN⟩ := exists_nat_ge (C + 1)
  have hbox : ∀ᵐ ω ∂I.Q F, (R ω).1.1 ⌊u ω⌋ ∈ Calibration.vertexBox N ∧
      (R ω).1.1 (⌊u ω⌋ + 1) ∈ Calibration.vertexBox N := by
    filter_upwards [htr, hub] with ω hω hb
    have hpt := norm_walkPoint_le_of_track I hZ ω hω hb
    have he := Roads.endpoint_norm_le_of_mem_segment ((R ω).2.1 _) (Roads.walkPoint_mem_segment (R ω) (u ω))
    exact ⟨Roads.mem_vertexBox_of_norm_le (he.1.trans (by linarith only [hpt, hN])),
      Roads.mem_vertexBox_of_norm_le (he.2.trans (by linarith only [hpt, hN]))⟩
  have hR1 : Measurable (fun ω => (R ω).1) := measurable_subtype_coe.comp hRm
  have hf := Int.measurable_floor.comp hu
  let θ : I.Ω → ℝ := fun ω => u ω - (⌊u ω⌋ : ℤ)
  have hθ : Measurable θ := hu.sub ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp hf)
  have ht0 (ω : I.Ω) : 0 ≤ θ ω := Roads.occurrenceFraction_nonneg _
  have ht1 (ω : I.Ω) : θ ω ≤ 1 := Roads.occurrenceFraction_le_one _
  have hv0 := Recipes.Integrator.integrable_vertexPotential_finite hPF hp hMoment hμ I w
    (Calibration.vertexBox N) (fun ω => (R ω).1.1 ⌊u ω⌋) (Roads.measurable_walkVertex hR1 hf)
    (hbox.mono (fun _ h => h.1))
  have hv1 := Recipes.Integrator.integrable_vertexPotential_finite hPF hp hMoment hμ I w
    (Calibration.vertexBox N) (fun ω => (R ω).1.1 (⌊u ω⌋ + 1))
    (Roads.measurable_walkVertex hR1 (hf.add_const 1)) (hbox.mono (fun _ h => h.2))
  have hh (shift : ℤ) (hs : shift = 0 ∨ shift = 1) :
      Integrable (fun ω => I.f.h (toPlane ((R ω).1.1 (⌊u ω⌋ + shift)))) (I.Q F) := by
    have hm : Measurable (fun ω => I.f.h (toPlane ((R ω).1.1 (⌊u ω⌋ + shift)))) :=
      (measurable_of_countable (fun z : ℤ × ℤ => I.f.h (toPlane z))).comp
        (Roads.measurable_walkVertex hR1 (hf.add_const shift))
    apply (integrable_const (‖I.f.h‖ * (C + 1))).mono' hm.aestronglyMeasurable
    filter_upwards [htr, hub] with ω hω hb
    have hpt := norm_walkPoint_le_of_track I hZ ω hω hb
    have he := Roads.endpoint_norm_le_of_mem_segment ((R ω).2.1 _) (Roads.walkPoint_mem_segment (R ω) (u ω))
    have hv : ‖toPlane ((R ω).1.1 (⌊u ω⌋ + shift))‖ ≤ C + 1 := by
      rcases hs with rfl | rfl
      · simpa only [add_zero] using he.1.trans (by linarith only [hpt])
      · exact he.2.trans (by linarith only [hpt])
    exact (I.f.h.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have hB0 : Integrable (fun ω => Gauges.calibration hPF hp hMoment hμ I.f (Gauges.environment I w ω) 0
      ((R ω).1.1 ⌊u ω⌋)) (I.Q F) := by
    have h0 := hh 0 (Or.inl rfl)
    simp only [add_zero] at h0
    refine (hv0.add h0).congr ?_
    filter_upwards [] with ω
    simp only [Pi.add_apply]
    ring
  have hB1 : Integrable (fun ω => Gauges.calibration hPF hp hMoment hμ I.f (Gauges.environment I w ω) 0
      ((R ω).1.1 (⌊u ω⌋ + 1))) (I.Q F) := by
    refine (hv1.add (hh 1 (Or.inr rfl))).congr ?_
    filter_upwards [] with ω
    simp only [Pi.add_apply]
    ring
  have hprod := (hB1.sub hB0).bdd_mul hθ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => show ‖θ ω‖ ≤ (1 : ℝ) by
      rw [Real.norm_eq_abs, abs_of_nonneg (ht0 ω)]
      exact ht1 ω)
  apply (hB0.add hprod).congr
  filter_upwards [] with ω
  simp only [Roads.occurrencePotential, Roads.interpolateSequence, Pi.add_apply, Pi.sub_apply, θ]
  ring

end Calibration

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
