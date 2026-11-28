/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.Psi.CellAveragesAvg

/-!
# Convergence in probability of the random-offset cell averages (Markov step)

If the cell terms `T ω u` are almost surely the shifts `f (θ_u ω)` of a bounded observable, the
random-offset cell averages leave the mean by more than `δ` with probability tending to zero
(Markov's inequality on the `L¹` convergence of the cell averages of a bounded observable).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartD

private theorem cellMk_meas {f : Config → ℝ} (hfm : Measurable f) (N : ℕ) (c : ℝ) :
    Measurable fun p : Config × (ℤ × ℤ) =>
      |(∑ k ∈ boxFinset N, f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
        ((boxFinset N).card : ℝ) - c| := by
  refine measurable_from_prod_countable_left fun y => ?_
  exact continuous_abs.measurable.comp (Measurable.sub_const (Measurable.div_const
    (Finset.measurable_sum _ fun k _ =>
      hfm.comp (measurable_latticeShift (blockOrigin N y 0 + k))) _) _)

private theorem cellMk_finite (N : ℕ) : IsFiniteMeasure (uniformBox N) := by
  refine ⟨?_⟩
  have hne : ((boxFinset N).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (card_boxFinset_pos N).ne'
  have : uniformBox N univ = 1 := by
    simp only [uniformBox, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)
  rw [this]; exact ENNReal.one_lt_top

private theorem cellMk_abs_avg {f : Config → ℝ} {C : ℝ} (hfb : ∀ ω, |f ω| ≤ C) (N : ℕ)
    (F : ℤ × ℤ → Config) :
    |(∑ k ∈ boxFinset N, f (F k)) / ((boxFinset N).card : ℝ)| ≤ C := by
  have hcpos : (0 : ℝ) < ((boxFinset N).card : ℝ) := by exact_mod_cast card_boxFinset_pos N
  rw [abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos]
  calc |∑ k ∈ boxFinset N, f (F k)|
      ≤ ∑ k ∈ boxFinset N, C :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hfb _)
    _ = C * (boxFinset N).card := by simp [mul_comm]

private theorem cellMk_markov (P : Measure Config) [IsProbabilityMeasure P] {f : Config → ℝ}
    (hfm : Measurable f) {C : ℝ} (hfb : ∀ ω, |f ω| ≤ C) {δ : ℝ} (N : ℕ) :
    δ * (P.prod (uniformBox N)).real {p : Config × (ℤ × ℤ) |
      δ ≤ |(∑ k ∈ boxFinset N, f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
        ((boxFinset N).card : ℝ) - ∫ ω, f ω ∂P|} ≤
    ∫ p, |(∑ k ∈ boxFinset N, f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
        ((boxFinset N).card : ℝ) - ∫ ω, f ω ∂P| ∂(P.prod (uniformBox N)) := by
  have := cellMk_finite N
  have hEb : |∫ ω, f ω ∂P| ≤ C := by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := f) (C := C)
      (Filter.Eventually.of_forall fun ω => by simpa using hfb ω)
    simpa using this
  have hint : Integrable (fun p : Config × (ℤ × ℤ) =>
      |(∑ k ∈ boxFinset N, f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
        ((boxFinset N).card : ℝ) - ∫ ω, f ω ∂P|) (P.prod (uniformBox N)) := by
    refine Integrable.of_bound (cellMk_meas hfm N _).aestronglyMeasurable (2 * C)
      (Filter.Eventually.of_forall fun p => ?_)
    have h1 := cellMk_abs_avg hfb N (fun k => latticeShift (blockOrigin N p.2 0 + k) p.1)
    have h2 := abs_sub (a := (∑ k ∈ boxFinset N, f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
        ((boxFinset N).card : ℝ)) (b := ∫ ω, f ω ∂P)
    rw [Real.norm_eq_abs, abs_abs]
    linarith
  exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun p => abs_nonneg _) hint δ

private theorem cellMk_le {P : Measure Config} [IsProbabilityMeasure P] {f : Config → ℝ}
    (hfm : Measurable f) {C : ℝ} (hfb : ∀ ω, |f ω| ≤ C) {δ : ℝ} (hδ : 0 < δ) (N : ℕ)
    (S : Set (Config × (ℤ × ℤ))) (hS : S ⊆ {p : Config × (ℤ × ℤ) |
      δ ≤ |(∑ k ∈ boxFinset N, f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
        ((boxFinset N).card : ℝ) - ∫ ω, f ω ∂P|}) :
    (P.prod (uniformBox N)) S ≤ ENNReal.ofReal ((∫ p, |(∑ k ∈ boxFinset N,
      f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
        ((boxFinset N).card : ℝ) - ∫ ω, f ω ∂P| ∂(P.prod (uniformBox N))) / δ) := by
  have := cellMk_finite N
  have h := cellMk_markov P hfm hfb (δ := δ) N
  have h2 : (P.prod (uniformBox N)).real S ≤ (∫ p, |(∑ k ∈ boxFinset N,
      f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
        ((boxFinset N).card : ℝ) - ∫ ω, f ω ∂P| ∂(P.prod (uniformBox N))) / δ := by
    rw [le_div_iff₀ hδ, mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hS) hδ.le).trans h
  calc (P.prod (uniformBox N)) S = ENNReal.ofReal ((P.prod (uniformBox N)).real S) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h2

/-- Convergence in probability of the random-offset cell averages: if the cell terms are almost surely
the shifts of a bounded observable `f`, the averages leave the mean by more than `δ` with probability
tending to zero. -/
theorem tendsto_measure_cellAverage_deviation (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {f : Config → ℝ} (hfm : Measurable f) {C : ℝ}
    (hfb : ∀ ω, |f ω| ≤ C) {T : Config → ℤ × ℤ → ℝ}
    (hT : ∀ᵐ ω ∂P, ∀ u : ℤ × ℤ, T ω u = f (latticeShift u ω)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => (P.prod (uniformBox N)) {p : Config × (ℤ × ℤ) |
      (∑ k ∈ boxFinset N, T p.1 (blockOrigin N p.2 0 + k)) / ((boxFinset N).card : ℝ) <
        (∫ ω, f ω ∂P) - δ}) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (P.prod (uniformBox N)) {p : Config × (ℤ × ℤ) |
      (∫ ω, f ω ∂P) + δ <
        (∑ k ∈ boxFinset N, T p.1 (blockOrigin N p.2 0 + k)) / ((boxFinset N).card : ℝ)})
      atTop (𝓝 0) := by
  have hmain := tendsto_integral_abs_cellAverage_sub P hP hfm hfb
  have hbd : Tendsto (fun N : ℕ => ENNReal.ofReal ((∫ p, |(∑ k ∈ boxFinset N,
      f (latticeShift (blockOrigin N p.2 0 + k) p.1)) / ((boxFinset N).card : ℝ) - ∫ ω, f ω ∂P|
        ∂(P.prod (uniformBox N))) / δ)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hmain.div_const δ)
    simpa using this
  have hae : ∀ N : ℕ, ∀ᵐ p ∂(P.prod (uniformBox N)), ∀ k : ℤ × ℤ,
      T p.1 k = f (latticeShift k p.1) := fun N =>
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := uniformBox N)).ae hT
  have hrew : ∀ N : ℕ, ∀ᵐ p ∂(P.prod (uniformBox N)),
      (∑ k ∈ boxFinset N, T p.1 (blockOrigin N p.2 0 + k)) / ((boxFinset N).card : ℝ) =
        (∑ k ∈ boxFinset N, f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
          ((boxFinset N).card : ℝ) := by
    intro N
    filter_upwards [hae N] with p hp
    simp only [hp]
  refine ⟨?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd (fun N => zero_le)
      (fun N => ?_)
    have := cellMk_le hfm hfb hδ N (S := {p : Config × (ℤ × ℤ) |
      (∑ k ∈ boxFinset N, f (latticeShift (blockOrigin N p.2 0 + k) p.1)) /
        ((boxFinset N).card : ℝ) < (∫ ω, f ω ∂P) - δ}) (P := P) (fun p hp => by
          simp only [mem_ofPred_eq] at hp ⊢
          rw [le_abs]; right; linarith)
    refine le_trans (le_of_eq (measure_congr ?_)) this
    filter_upwards [hrew N] with p hp
    simp only [hp]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd (fun N => zero_le)
      (fun N => ?_)
    have := cellMk_le hfm hfb hδ N (S := {p : Config × (ℤ × ℤ) |
      (∫ ω, f ω ∂P) + δ < (∑ k ∈ boxFinset N,
        f (latticeShift (blockOrigin N p.2 0 + k) p.1)) / ((boxFinset N).card : ℝ)}) (P := P)
      (fun p hp => by
          simp only [mem_ofPred_eq] at hp ⊢
          rw [le_abs]; left; linarith)
    refine le_trans (le_of_eq (measure_congr ?_)) this
    filter_upwards [hrew N] with p hp
    simp only [hp]

end AhlbergHoffman.A2.PartD
