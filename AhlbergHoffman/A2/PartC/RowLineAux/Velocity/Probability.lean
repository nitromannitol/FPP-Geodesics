/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Length
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Dynamics.Ergodic.Conservative

/-! # Absolute continuity of small-event limits and recurrence of the integer mark -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC.RowVelocity

/-- Absolute continuity between finite measures preserves convergence of event measures to zero. -/
theorem tendsto_measure_zero_of_ac {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hac : μ ≪ ν)
    {E : ℕ → Set X} (hE : Tendsto (fun n => ν (E n)) atTop (𝓝 0)) :
    Tendsto (fun n => μ (E n)) atTop (𝓝 0) := by
  have hi : ∫⁻ x, μ.rnDeriv ν x ∂ν ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top μ univ) Measure.lintegral_rnDeriv_le
  have hh := tendsto_setLIntegral_zero hi hE
  simpa only [Measure.setLIntegral_rnDeriv hac] using hh

/-- The high-probability length event remains high probability under an absolutely
continuous environment law. The coefficient is chosen nonnegative. -/
theorem exists_lengthEvent_compl_tendsto {P ν : Measure Config}
    [IsProbabilityMeasure P] [IsFiniteMeasure ν] (hP : HasLinearGeodesicLength P) (hac : ν ≪ P) :
    ∃ C : ℝ, 0 ≤ C ∧ Tendsto (fun n => ν (lengthEvent C n)ᶜ) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hP
  have hbase : Tendsto (fun n => P (lengthEvent C n)ᶜ) atTop (𝓝 0) := by
    have hh := ((ENNReal.continuous_sub_left (by simp : (1 : ℝ≥0∞) ≠ ∞)).tendsto 1).comp hC
    rw [tsub_self] at hh
    convert hh using 1
    funext n
    rw [measure_compl (measurableSet_lengthEvent C n) (measure_ne_top _ _), measure_univ]
    rfl
  have hsub (n : ℕ) : lengthEvent C n ⊆ lengthEvent (max C 0) n := by
    intro ω hω x y hx hy p hp hg
    exact (hω x y hx hy p hp hg).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg n))
  refine ⟨max C 0, le_max_right C 0, tendsto_measure_zero_of_ac hac ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbase (fun _ => zero_le)
    (fun n => measure_mono (compl_subset_compl.2 (hsub n)))

/-- On a finite measure space, a measurable integer mark returns to its initial value
infinitely often at almost every state. No integrability of the mark is needed. -/
theorem ae_frequently_mark_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : X → ℤ} (hA : Measurable A) :
    ∀ᵐ w ∂μ, ∃ᶠ n in atTop, A (T^[n] w) = A w := by
  have hr : ∀ a : ℤ, ∀ᵐ w ∂μ, A w = a → ∃ᶠ n in atTop, A (T^[n] w) = a := by
    intro a
    exact hT.conservative.ae_mem_imp_frequently_image_mem
      ((hA (measurableSet_singleton a)).nullMeasurableSet)
  filter_upwards [ae_all_iff.2 hr] with w hw
  exact hw (A w) rfl

/-- Any almost sure finite limit of the rescaled integer-mark increment is zero.
This recurrence proof replaces convergence in probability of the stationary marks. -/
theorem ae_mark_increment_limit_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : X → ℤ} (hA : Measurable A) :
    ∀ᵐ w ∂μ, ∀ v : ℝ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ((A (T^[n] w) : ℝ) - A w)) atTop (𝓝 v) → v = 0 := by
  filter_upwards [ae_frequently_mark_eq hT hA] with w hw v hv
  apply tendsto_nhds_unique_of_frequently_eq hv tendsto_const_nhds
  exact hw.mono fun n hn => by rw [hn, sub_self, mul_zero]

end AhlbergHoffman.A2.PartC.RowVelocity
