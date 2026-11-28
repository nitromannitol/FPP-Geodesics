/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.Transport
public import AhlbergHoffman.Strict.R415.P4.Probability.WeakTwoAlgebra
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! # Finite independent maxima and collection bounds -/

public noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

variable {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]

theorem iid_finite_maximum_probability {ι : Type*} [Fintype ι] (Y : ι → Ω → ℝ≥0)
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y Q) (t p : ℝ)
    (hp : ∀ i, Q.real {ω | t < (Y i ω : ℝ)} = p) :
    Q.real {ω | ∃ i, t < (Y i ω : ℝ)} = 1 - (1 - p) ^ Fintype.card ι := by
  classical
  have hYr (i : ι) : Measurable (fun ω => (Y i ω : ℝ)) := by
    simpa only [Function.comp_def] using measurable_coe_nnreal_real.comp (hY i)
  let E := {ω | ∃ i, t < (Y i ω : ℝ)}
  have hE : MeasurableSet E := by
    have heq : E = ⋃ i, {ω | t < (Y i ω : ℝ)} := by ext ω; simp only [E, mem_ofPred_eq, mem_iUnion]
    rw [heq]
    exact MeasurableSet.iUnion (fun i => measurableSet_lt measurable_const
      (hYr i))
  have hi : iIndepFun (fun i ω => (Y i ω : ℝ)) Q := by
    simpa only [Function.comp_def] using hind.comp (fun _ x => (x : ℝ)) (fun _ => measurable_coe_nnreal_real)
  have hinter : Eᶜ = ⋂ i ∈ (univ : Finset ι), (fun ω => (Y i ω : ℝ)) ⁻¹' Iic t := by
    ext ω
    simp only [E, mem_compl_iff, mem_ofPred_eq, not_exists, not_lt, mem_iInter,
      Finset.mem_univ, true_implies, Set.mem_preimage, Set.mem_Iic]
  have hm (i : ι) : Q.real ((fun ω => (Y i ω : ℝ)) ⁻¹' Iic t) = 1 - p := by
    have heq : ((fun ω => (Y i ω : ℝ)) ⁻¹' Iic t) = {ω | t < (Y i ω : ℝ)}ᶜ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, mem_compl_iff, mem_ofPred_eq, not_lt]
    rw [heq, probReal_compl_eq_one_sub (measurableSet_lt measurable_const
      (hYr i)), hp]
  have hprod := hi.measure_inter_preimage_eq_mul univ (sets := fun _ => Iic t)
    (fun _ _ => measurableSet_Iic)
  have hreal : Q.real Eᶜ = (1 - p) ^ Fintype.card ι := by
    rw [Measure.real, hinter, hprod, ENNReal.toReal_prod]
    change (∏ i : ι, Q.real ((fun ω => (Y i ω : ℝ)) ⁻¹' Iic t)) = _
    simp only [hm, prod_const, card_univ]
  have hadd := probReal_add_probReal_compl (μ := Q) hE
  rw [hreal] at hadd
  linarith only [hadd]

omit [IsProbabilityMeasure Q] in
theorem collection_exceedance_le (Λ : Submodule ℤ Plane) [DiscreteTopology Λ]
    (Y : Λ → Ω → ℝ≥0) (hY : ∀ z, Measurable (Y z))
    (K : Set Plane) (r₀ L : ℝ) (x : Plane) {ι : Type*} [Fintype ι]
    (z : ι → Λ) (hbox : ∀ i, ‖(z i : Plane) - x‖ ≤ L) {A t : ℝ}
    (hA : 0 ≤ A) (ht : 0 < t)
    (hmean : (∫⁻ ω, (collectionMaximum Λ Y K r₀ L x ω : ℝ≥0∞) ∂Q) ≤ ENNReal.ofReal A) :
    Q.real {ω | ∃ i, t < (Y (z i) ω : ℝ)} ≤ A / t := by
  let G := collectionMaximum Λ Y K r₀ L x
  have hmG : Measurable (fun ω => (G ω : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (measurable_collectionMaximum Λ Y hY K r₀ L x)
  have hincl : {ω | ∃ i, t < (Y (z i) ω : ℝ)} ⊆ {ω | ENNReal.ofReal t ≤ (G ω : ℝ≥0∞)} := by
    rintro ω ⟨i, hi⟩
    have hbound := singleton_le_collectionMaximum Λ Y K r₀ L x (z i) (hbox i) ω
    have hreal : t ≤ (G ω : ℝ) := hi.le.trans (NNReal.coe_le_coe.2 hbound)
    change (Real.toNNReal t : ℝ≥0∞) ≤ (G ω : ℝ≥0∞)
    apply ENNReal.coe_le_coe.2
    apply NNReal.coe_le_coe.1
    simpa only [Real.coe_toNNReal _ ht.le] using hreal
  have hb : ENNReal.ofReal t * Q {ω | ∃ i, t < (Y (z i) ω : ℝ)} ≤ ENNReal.ofReal A :=
    ((mul_le_mul' le_rfl (measure_mono hincl)).trans
      (mul_meas_ge_le_lintegral hmG _)).trans hmean
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le,
    ENNReal.toReal_ofReal hA] at hr
  exact (le_div_iff₀ ht).2 (by simpa only [Measure.real, mul_comm] using hr)

end AhlbergHoffman.Strict.R415.P4
