/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.SI.Coupling

/-! # The exact probability of no successful lowering coin -/

public section

open MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal unitInterval

namespace AhlbergHoffman.Strict.SI

theorem measurableSet_no_success {E : Finset Edge} (H : Finset ↥E) :
    MeasurableSet {a : SIAuxiliary E | ∀ e ∈ H, (a e).1 = false} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (measurable_pi_apply e).fst measurable_const

theorem measure_no_success (F : Measure ℝ≥0) [IsProbabilityMeasure F] {aLo : ℝ≥0}
    (hL : F (Iic aLo) ≠ 0) (ε : I) {E : Finset Edge} (H : Finset ↥E) :
    (siAuxiliaryLaw F aLo ε E) {a | ∀ e ∈ H, (a e).1 = false} =
      ENNReal.ofReal ((1 - (ε : ℝ)) ^ H.card) := by
  let : IsProbabilityMeasure (F[|Iic aLo]) := cond_isProbabilityMeasure hL
  let μ := (bernoulliMeasure true false ε).prod (F[|Iic aLo])
  have hind := iIndepFun_pi (μ := fun _ : ↥E => μ) (X := fun _ x => x)
    (fun _ => measurable_id.aemeasurable)
  have hevent : {a : SIAuxiliary E | ∀ e ∈ H, (a e).1 = false} =
      ⋂ e ∈ H, (fun a : SIAuxiliary E => a e) ⁻¹' {x | x.1 = false} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
  have hprod : (siAuxiliaryLaw F aLo ε E) {a | ∀ e ∈ H, (a e).1 = false} =
      ∏ e ∈ H, (siAuxiliaryLaw F aLo ε E) {a | (a e).1 = false} := by
    rw [hevent]
    exact hind.meas_biInter (S := H) (s := fun e => {a | (a e).1 = false})
      (fun e _ => ⟨{x : Bool × ℝ≥0 | x.1 = false},
        measurableSet_eq_fun measurable_fst measurable_const, rfl⟩)
  rw [hprod]
  have hone (e : ↥E) : (siAuxiliaryLaw F aLo ε E) {a | (a e).1 = false} =
      ENNReal.ofReal (1 - (ε : ℝ)) := by
    have he := (measurePreserving_eval (fun _ : ↥E => μ) e).measure_preimage
      (s := {x : Bool × ℝ≥0 | x.1 = false})
      (measurableSet_eq_fun measurable_fst measurable_const).nullMeasurableSet
    change (siAuxiliaryLaw F aLo ε E) {a | (a e).1 = false} = μ {x | x.1 = false} at he
    rw [he]
    have hset : {x : Bool × ℝ≥0 | x.1 = false} = {false} ×ˢ univ := by ext x; simp
    rw [hset, Measure.prod_prod, measure_univ, mul_one,
      bernoulliMeasure_apply_of_notMem_of_mem ε (measurableSet_singleton _) (by simp) (by simp)]
    rw [← unitInterval.coe_symm_eq]
    exact (ENNReal.ofReal_coe_nnreal (p := unitInterval.toNNReal (σ ε))).symm
  simp_rw [hone]
  rw [Finset.prod_const, ← ENNReal.ofReal_pow (sub_nonneg.mpr (unitInterval.le_one ε))]

theorem measure_no_success_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] {aLo : ℝ≥0}
    (hL : F (Iic aLo) ≠ 0) (ε : I) {E : Finset Edge} (H : Finset ↥E) :
    (siAuxiliaryLaw F aLo ε E) {a | ∀ e ∈ H, (a e).1 = false} ≤
      ENNReal.ofReal (Real.exp (-(ε : ℝ) * H.card)) := by
  rw [measure_no_success F hL ε H]
  apply ENNReal.ofReal_le_ofReal
  calc (1 - (ε : ℝ)) ^ H.card ≤ Real.exp (-(ε : ℝ)) ^ H.card :=
      pow_le_pow_left₀ (sub_nonneg.mpr (unitInterval.le_one ε))
        (by simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(ε : ℝ))) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

end AhlbergHoffman.Strict.SI
