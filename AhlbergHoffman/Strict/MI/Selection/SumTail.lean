/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Selection.FiniteSum

/-! # The heavy-tail coordinate-path estimate -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

variable {P : Measure Config} [IsProbabilityMeasure P]
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The source's elementary truncation estimate for a sum of distinct edge weights. -/
theorem measure_sum_gt_two_mul_le (hPF : IsIIDWeights P F)
    (hF : Integrable (fun u : ℝ≥0 => (u : ℝ)) F) {R : ℕ} (e : Fin R → Edge)
    (he : Function.Injective e) {p t : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) (ht : 0 < t)
    (hMoment : ∫⁻ u, (u : ℝ≥0∞) ^ p ∂F < ∞) (hmean : R * meanWeight F ≤ t) :
    P {ω | 2 * t < ∑ i : Fin R, (ω (e i) : ℝ)} ≤
      ENNReal.ofReal (2 * R * (∫ u : ℝ≥0, (u : ℝ) ^ p ∂F) / t ^ p) := by
  classical
  let K : ℝ := ∫ u : ℝ≥0, (u : ℝ) ^ p ∂F
  let Y : Config → ℝ := fun ω => ∑ i : Fin R, min (ω (e i) : ℝ) t
  have hK : 0 ≤ K := integral_nonneg fun u => Real.rpow_nonneg u.coe_nonneg p
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hmeanY : (∫ ω, Y ω ∂P) ≤ t := (integral_sum_min_le hPF hF e ht.le).trans hmean
  have hY : MemLp Y 2 P := by
    have hsum := memLp_finsetSum' Finset.univ (fun (i : Fin R) _ => memLp_min_edge hPF ht.le (e i))
    have hfun : (∑ i : Fin R, fun ω : Config => min (ω (e i) : ℝ) t) = Y := by
      funext ω
      simp only [Finset.sum_apply, Y]
    rw [hfun] at hsum
    exact hsum
  have hVar : Var[Y; P] ≤ (R : ℝ) * t ^ (2 - p) * K :=
    variance_sum_min_le hPF e he ht hp hp₂ hMoment
  have hprod : t ^ (2 - p) * t ^ p = t ^ (2 : ℕ) := by
    rw [← Real.rpow_add ht, sub_add_cancel, Real.rpow_two]
  have hdiv : ((R : ℝ) * t ^ (2 - p) * K) / t ^ (2 : ℕ) = (R : ℝ) * K / t ^ p := by
    apply (div_eq_div_iff (pow_ne_zero 2 ht.ne') htp.ne').mpr
    calc ((R : ℝ) * t ^ (2 - p) * K) * t ^ p = (R : ℝ) * K * (t ^ (2 - p) * t ^ p) := by ring
      _ = _ := by rw [hprod]
  have hcheb : P {ω | t < Y ω - ∫ ω', Y ω' ∂P} ≤ ENNReal.ofReal ((R : ℝ) * K / t ^ p) := by
    calc
      P {ω | t < Y ω - ∫ ω', Y ω' ∂P} ≤ P {ω | t ≤ |Y ω - ∫ ω', Y ω' ∂P|} :=
        measure_mono fun ω hω => by
          change t < Y ω - ∫ ω', Y ω' ∂P at hω
          change t ≤ |Y ω - ∫ ω', Y ω' ∂P|
          exact hω.le.trans (le_abs_self _)
      _ ≤ ENNReal.ofReal (Var[Y; P] / t ^ 2) := meas_ge_le_variance_div_sq hY ht
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [← hdiv]
        exact div_le_div_of_nonneg_right hVar (sq_nonneg t)
  have hbig : P {ω | ∃ i : Fin R, t < (ω (e i) : ℝ)} ≤
      ENNReal.ofReal ((R : ℝ) * K / t ^ p) := by
    rw [Set.ofPred_exists]
    calc
      P (⋃ i : Fin R, {ω | t < (ω (e i) : ℝ)}) ≤
          ∑ i : Fin R, P {ω | t < (ω (e i) : ℝ)} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin R, ENNReal.ofReal (K / t ^ p) :=
        Finset.sum_le_sum fun i _ => measure_weight_gt_le_moment hPF hp ht hMoment (e i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg R), ENNReal.ofReal_natCast]
  have hsub : {ω | 2 * t < ∑ i : Fin R, (ω (e i) : ℝ)} ⊆
      {ω | ∃ i : Fin R, t < (ω (e i) : ℝ)} ∪ {ω | t < Y ω - ∫ ω', Y ω' ∂P} := by
    intro ω hω
    change 2 * t < ∑ i : Fin R, (ω (e i) : ℝ) at hω
    by_cases h : ∃ i : Fin R, t < (ω (e i) : ℝ)
    · exact Or.inl h
    · right
      change t < Y ω - ∫ ω', Y ω' ∂P
      have heq : Y ω = ∑ i : Fin R, (ω (e i) : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact min_eq_left (not_lt.mp fun hi => h ⟨i, hi⟩)
      rw [heq]
      linarith only [hω, hmeanY]
  calc
    P {ω | 2 * t < ∑ i : Fin R, (ω (e i) : ℝ)} ≤
        P ({ω | ∃ i : Fin R, t < (ω (e i) : ℝ)} ∪ {ω | t < Y ω - ∫ ω', Y ω' ∂P}) :=
      measure_mono hsub
    _ ≤ P {ω | ∃ i : Fin R, t < (ω (e i) : ℝ)} + P {ω | t < Y ω - ∫ ω', Y ω' ∂P} :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal ((R : ℝ) * K / t ^ p) + ENNReal.ofReal ((R : ℝ) * K / t ^ p) :=
      add_le_add hbig hcheb
    _ = _ := by
      rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg (Nat.cast_nonneg R) hK) htp.le)
        (div_nonneg (mul_nonneg (Nat.cast_nonneg R) hK) htp.le)]
      congr 1
      dsimp only [K]
      ring

end AhlbergHoffman.Strict.MI
