/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Selection.MomentBounds

/-! # Truncated finite sums of independent edge weights -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

variable {P : Measure Config} [IsProbabilityMeasure P]
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]

omit [IsProbabilityMeasure F] in
/-- A one-edge Markov bound in the real-valued moment normalization. -/
theorem measure_weight_gt_le_moment (hPF : IsIIDWeights P F) {p t : ℝ}
    (hp : 0 < p) (ht : 0 < t) (hMoment : ∫⁻ u, (u : ℝ≥0∞) ^ p ∂F < ∞) (e : Edge) :
    P {ω | t < (ω e : ℝ)} ≤
      ENNReal.ofReal ((∫ u : ℝ≥0, (u : ℝ) ^ p ∂F) / t ^ p) := by
  have hpow : Integrable (fun u : ℝ≥0 => (u : ℝ) ^ p) F := integrable_weight_rpow hp.le hMoment
  have hI : Integrable (fun ω : Config => (ω e : ℝ) ^ p) P := (hPF.2 e).integrable_comp hpow
  have hmean : (∫ ω : Config, (ω e : ℝ) ^ p ∂P) = ∫ u : ℝ≥0, (u : ℝ) ^ p ∂F :=
    (hPF.2 e).integral_comp hpow.aestronglyMeasurable
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω => Real.rpow_nonneg (ω e).coe_nonneg p) hI (t ^ p)
  rw [hmean] at hmark
  have htail : P.real {ω | t ^ p ≤ (ω e : ℝ) ^ p} ≤
      (∫ u : ℝ≥0, (u : ℝ) ^ p ∂F) / t ^ p := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos ht p), mul_comm]
    exact hmark
  calc
    P {ω | t < (ω e : ℝ)} ≤ P {ω | t ^ p ≤ (ω e : ℝ) ^ p} :=
      measure_mono fun ω hω => Real.rpow_le_rpow ht.le hω.le hp.le
    _ = ENNReal.ofReal (P.real {ω | t ^ p ≤ (ω e : ℝ) ^ p}) :=
      (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal htail

omit [IsProbabilityMeasure P] in
theorem memLp_min_edge (hPF : IsIIDWeights P F) {t : ℝ} (ht : 0 ≤ t) (e : Edge) :
    MemLp (fun ω : Config => min (ω e : ℝ) t) 2 P :=
  (hPF.2 e).memLp_comp (memLp_min_weight ht)

/-- The mean of a truncated sum is at most the untruncated coordinate mean. -/
theorem integral_sum_min_le (hPF : IsIIDWeights P F)
    (hF : Integrable (fun u : ℝ≥0 => (u : ℝ)) F) {R : ℕ} (e : Fin R → Edge)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω : Config, ∑ i : Fin R, min (ω (e i) : ℝ) t ∂P) ≤ R * meanWeight F := by
  have hI (i : Fin R) : Integrable (fun ω : Config => min (ω (e i) : ℝ) t) P :=
    (memLp_min_edge hPF ht (e i)).integrable (by norm_num)
  have hIF : Integrable (fun u : ℝ≥0 => min (u : ℝ) t) F :=
    (memLp_min_weight ht).integrable (by norm_num)
  calc
    (∫ ω : Config, ∑ i : Fin R, min (ω (e i) : ℝ) t ∂P) =
        ∑ i : Fin R, ∫ ω : Config, min (ω (e i) : ℝ) t ∂P :=
      integral_finsetSum _ fun i _ => hI i
    _ ≤ ∑ _i : Fin R, meanWeight F := by
      apply Finset.sum_le_sum
      intro i _
      have heq : (∫ ω : Config, min (ω (e i) : ℝ) t ∂P) =
          ∫ u : ℝ≥0, min (u : ℝ) t ∂F := (hPF.2 (e i)).integral_comp hIF.aestronglyMeasurable
      rw [heq]
      exact integral_mono hIF hF fun _ => min_le_left _ _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The variance bound uses independence only for distinct edges. -/
theorem variance_sum_min_le (hPF : IsIIDWeights P F) {R : ℕ} (e : Fin R → Edge)
    (he : Function.Injective e) {t p : ℝ} (ht : 0 < t) (hp : 0 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ u, (u : ℝ≥0∞) ^ p ∂F < ∞) :
    Var[fun ω : Config => ∑ i : Fin R, min (ω (e i) : ℝ) t; P] ≤
      R * t ^ (2 - p) * ∫ u : ℝ≥0, (u : ℝ) ^ p ∂F := by
  let X : Fin R → Config → ℝ := fun i ω => min (ω (e i) : ℝ) t
  have hX (i : Fin R) : MemLp (X i) 2 P := memLp_min_edge hPF ht.le (e i)
  have hpair : Set.Pairwise (Finset.univ : Finset (Fin R))
      (fun i j => IndepFun (X i) (X j) P) := by
    intro i _ j _ hij
    exact (hPF.1.indepFun (he.ne hij)).comp
      (measurable_id.coe_nnreal_real.min measurable_const)
      (measurable_id.coe_nnreal_real.min measurable_const)
  have hsq (i : Fin R) : (∫ ω, (X i ω) ^ 2 ∂P) =
      ∫ u : ℝ≥0, (min (u : ℝ) t) ^ 2 ∂F :=
    (hPF.2 (e i)).integral_comp (memLp_min_weight ht.le).integrable_sq.aestronglyMeasurable
  calc
    Var[fun ω : Config => ∑ i : Fin R, min (ω (e i) : ℝ) t; P] =
        ∑ i : Fin R, Var[X i; P] := by
      have hsum := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hX i) hpair
      have hfun : (∑ i : Fin R, X i) = (fun ω : Config => ∑ i : Fin R, min (ω (e i) : ℝ) t) := by
        funext ω
        simp only [Finset.sum_apply, X]
      rw [hfun] at hsum
      exact hsum
    _ ≤ ∑ _i : Fin R, t ^ (2 - p) * ∫ u : ℝ≥0, (u : ℝ) ^ p ∂F := by
      apply Finset.sum_le_sum
      intro i _
      refine (variance_le_expectation_sq (hX i).aestronglyMeasurable).trans ?_
      change (∫ ω, (X i ω) ^ 2 ∂P) ≤ _
      rw [hsq]
      exact integral_min_weight_sq_le ht hp hp₂ hMoment
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end AhlbergHoffman.Strict.MI
