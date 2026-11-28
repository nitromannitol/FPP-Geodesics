/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.Psi.CellAveragesAux

/-!
# Random-offset cell averages of a bounded observable

For `U ∈ K_N` the shifted block average is the `K_N`-average at `θ_U ω`, which is equal in law to the
average at `ω`; the `L¹` ergodic theorem for box averages then gives the convergence.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartD

private theorem cellAvgAvg_meas {f : Config → ℝ} (hfm : Measurable f) (N : ℕ) (c : ℝ) :
    Measurable fun p : Config × (ℤ × ℤ) =>
      |(∑ k ∈ boxFinset N, f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
        ((boxFinset N).card : ℝ) - c| := by
  refine measurable_from_prod_countable_left fun y => ?_
  exact continuous_abs.measurable.comp (Measurable.sub_const (Measurable.div_const
    (Finset.measurable_sum _ fun k _ =>
      hfm.comp (measurable_latticeShift (blockOrigin N y 0 + k))) _) _)

private theorem cellAvgAvg_box_eq (N : ℕ) {F : ℤ × ℤ → ℝ} :
    ∑ k ∈ boxFinset N, F k = ∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N, F (i, j) := by
  rw [boxFinset, Finset.sum_product]

theorem tendsto_integral_abs_cellAverage_sub (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {f : Config → ℝ} (hfm : Measurable f) {C : ℝ}
    (hfb : ∀ ω, |f ω| ≤ C) :
    Tendsto (fun N : ℕ => ∫ p, |(∑ k ∈ boxFinset N, f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
      ((boxFinset N).card : ℝ) - ∫ ω, f ω ∂P| ∂(P.prod (uniformBox N))) atTop (𝓝 0) := by
  have hmain := tendsto_integral_abs_latticeSquareAverage_sub P hP hfm hfb
  refine hmain.congr fun N => ?_
  set E : ℝ := ∫ ω, f ω ∂P with hE
  set A : Config → ℝ := fun ω => (∑ k ∈ boxFinset N, f (latticeShift k ω)) /
    ((boxFinset N).card : ℝ) with hA
  have hAm : Measurable A :=
    Measurable.div_const (Finset.measurable_sum _ fun k _ => hfm.comp (measurable_latticeShift _)) _
  have hcard : ((boxFinset N).card : ℝ) = (2 * N + 1) ^ 2 := by
    rw [card_boxFinset]; push_cast; ring
  have hsq : ∀ ω, (∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      f (latticeShift (i, j) ω)) / (2 * N + 1) ^ 2 = A ω := by
    intro ω
    simp only [hA, hcard]
    rw [cellAvgAvg_box_eq N (F := fun k => f (latticeShift k ω))]
  simp_rw [hsq]
  -- decompose the offset integral
  set h : Config × (ℤ × ℤ) → ℝ := fun p =>
    |(∑ k ∈ boxFinset N, f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
      ((boxFinset N).card : ℝ) - E| with hh
  have hhm : Measurable h := cellAvgAvg_meas hfm N E
  have hEb : |E| ≤ C := by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := f) (C := C)
      (Filter.Eventually.of_forall fun ω => by simpa using hfb ω)
    simpa using this
  have hcpos : (0 : ℝ) < ((boxFinset N).card : ℝ) := by exact_mod_cast card_boxFinset_pos N
  have hbound : ∀ p, |h p| ≤ 2 * C := by
    intro p
    have h1 : |(∑ k ∈ boxFinset N, f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
        ((boxFinset N).card : ℝ)| ≤ C := by
      rw [abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos]
      calc |∑ k ∈ boxFinset N, f (latticeShift (blockOrigin N p.2 0 + k) p.1)|
          ≤ ∑ k ∈ boxFinset N, C :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hfb _)
        _ = C * (boxFinset N).card := by simp [mul_comm]
    have := abs_sub (a := (∑ k ∈ boxFinset N, f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
        ((boxFinset N).card : ℝ)) (b := E)
    show |(|(∑ k ∈ boxFinset N, f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
        ((boxFinset N).card : ℝ) - E|)| ≤ 2 * C
    rw [abs_abs]
    linarith
  have hfin : IsFiniteMeasure (uniformBox N) := by
    refine ⟨?_⟩
    have hne : ((boxFinset N).card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (card_boxFinset_pos N).ne'
    have : uniformBox N univ = 1 := by
      simp only [uniformBox, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
        measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)
    rw [this]; exact ENNReal.one_lt_top
  have hint : Integrable h (P.prod (uniformBox N)) :=
    Integrable.of_bound hhm.aestronglyMeasurable (2 * C)
      (Filter.Eventually.of_forall fun p => by simpa using hbound p)
  rw [integral_prod _ hint]
  have hin : ∀ ω, ∫ U, h (ω, U) ∂(uniformBox N) =
      ((boxFinset N).card : ℝ)⁻¹ * ∑ U ∈ boxFinset N, |A (latticeShift U ω) - E| := by
    intro ω
    unfold uniformBox
    rw [integral_smul_measure, integral_finsetSum_measure]
    · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun U hU => ?_
      simp only [hh, hA, blockOrigin_zero_of_mem_boxFinset hU, latticeShift_latticeShift]
    · intro U _
      exact Integrable.of_bound (Measurable.of_discrete (f := fun x => h (ω, x))).aestronglyMeasurable
        (2 * C) (Filter.Eventually.of_forall fun x => by simpa using hbound (ω, x))
  simp_rw [hin]
  have hAbs : Measurable fun ω => |A ω - E| :=
    continuous_abs.measurable.comp (hAm.sub_const E)
  have hAb : ∀ ω, |A ω - E| ≤ 2 * C := by
    intro ω
    have h1 : |A ω| ≤ C := by
      simp only [hA]
      rw [abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos]
      calc |∑ k ∈ boxFinset N, f (latticeShift k ω)|
          ≤ ∑ k ∈ boxFinset N, C :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hfb _)
        _ = C * (boxFinset N).card := by simp [mul_comm]
    have := abs_sub (a := A ω) (b := E)
    linarith
  have hI : ∀ U : ℤ × ℤ, ∫ ω, |A (latticeShift U ω) - E| ∂P = ∫ ω, |A ω - E| ∂P := by
    intro U
    have hmp := hP.1 U
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map (measurable_latticeShift U).aemeasurable hAbs.aestronglyMeasurable]
  have hintU : ∀ U : ℤ × ℤ, Integrable (fun ω => |A (latticeShift U ω) - E|) P := fun U =>
    Integrable.of_bound ((hAbs.comp (measurable_latticeShift U)).aestronglyMeasurable) (2 * C)
      (Filter.Eventually.of_forall fun ω => by simpa using hAb _)
  rw [integral_const_mul, integral_finsetSum _ fun U _ => hintU U]
  simp only [hI, Finset.sum_const, nsmul_eq_mul]
  field_simp

end AhlbergHoffman.A2.PartD
