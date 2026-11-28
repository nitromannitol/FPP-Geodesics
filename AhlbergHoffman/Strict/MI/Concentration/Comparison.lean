/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Concentration.Chernoff

/-! # Restriction error and its expected cost -/

public noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

open CurvatureVariance.Infra.FPP

theorem clippedWalkCost_le_length_mul (M : ℝ≥0) (ω : Config) {u v : ℤ × ℤ}
    (path : grid.Walk u v) : clippedWalkCost ω M path ≤ (M : ℝ) * path.length := by
  rw [clippedWalkCost_eq]
  induction path with
  | nil => simp only [AhlbergHoffman.Shape.walkCost_nil, NNReal.coe_zero,
      SimpleGraph.Walk.length_nil, Nat.cast_zero, mul_zero]; exact le_rfl
  | cons h path ih =>
    rw [AhlbergHoffman.Shape.walkCost_cons, NNReal.coe_add, SimpleGraph.Walk.length_cons,
      Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have he : (clipConfig M ω ⟨s(_, _), h⟩ : ℝ) ≤ M := by
      simp only [clipConfig, clipWeight_coe]
      exact_mod_cast min_le_right (ω ⟨s(_, _), h⟩) M
    linarith only [ih, he]

theorem restrictedClippedTime_le_length_mul (M : ℝ≥0) (z : ℤ × ℤ) (N : ℕ)
    (hN : l1Dist 0 (Bridge.toVertex z) ≤ N) (ω : Config) :
    restrictedClippedTime M z N hN ω ≤ (M : ℝ) * latticeL1 z := by
  obtain ⟨path, hp, hlen⟩ := exists_coordinate_path z
  have hpn : path.length = l1Dist 0 (Bridge.toVertex z) := by
    exact_mod_cast hlen.trans (l1Dist_toVertex z).symm
  exact (restrictedClippedTime_le_walkCost M z N hN ω path hp (hpn ▸ hN)).trans
    ((clippedWalkCost_le_length_mul M ω path).trans_eq (by rw [hlen]))

theorem integrable_restrictedClippedTime {P : Measure Config} [IsProbabilityMeasure P]
    (M : ℝ≥0) (z : ℤ × ℤ) (N : ℕ) (hN : l1Dist 0 (Bridge.toVertex z) ≤ N) :
    Integrable (restrictedClippedTime M z N hN) P := by
  apply (integrable_const ((M : ℝ) * latticeL1 z)).mono'
    (measurable_restrictedClippedTime M z N hN).aestronglyMeasurable
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg
      ((NNReal.coe_nonneg _).trans (clipped_passageTime_le_restricted M z N hN ω))]
    exact restrictedClippedTime_le_length_mul M z N hN ω

theorem measure_restrictedClippedTime_ne_le {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) {M : ℝ≥0} (hM : 0 < M)
    {ε C c : ℝ} (hε : 0 < ε)
    (hcheap : ∀ m : ℕ, 1 ≤ m → P (cheapPathEvent M ε m) ≤ ENNReal.ofReal (C * exp (-c * m)))
    {z : ℤ × ℤ} {N : ℕ} (hN : l1Dist 0 (Bridge.toVertex z) ≤ N)
    {γ : Config → grid.Walk 0 z} (hsel : ∀ᵐ ω ∂P, IsSelectedGeodesic ω M (γ ω)) :
    P {ω | restrictedClippedTime M z N hN ω ≠ (passageTime (clipConfig M ω) 0 z : ℝ)} ≤
      ENNReal.ofReal (exp (-ε * N / M + (exp 1 - 1) * meanWeight F * latticeL1 z / M)) +
        ENNReal.ofReal (C * exp (-c * (N + 1))) := by
  obtain ⟨path, hp, hlen⟩ := exists_coordinate_path z
  have hsub : ∀ᵐ ω ∂P,
      ω ∈ {ω | restrictedClippedTime M z N hN ω ≠ (passageTime (clipConfig M ω) 0 z : ℝ)} →
      ω ∈ {ω | ε * N ≤ clippedWalkCost ω M path} ∪ cheapPathEvent M ε (N + 1) := by
    filter_upwards [hsel] with ω hω hbad
    by_cases hc : ε * N ≤ clippedWalkCost ω M path
    · exact Or.inl hc
    · right
      have hlong : N < (γ ω).length := by
        by_contra h
        exact hbad (restrictedClippedTime_eq_of_selected_length_le hN hω (not_lt.mp h))
      refine ⟨z, γ ω, hω.1, by omega, ?_⟩
      exact (hω.2.1 path).trans ((not_le.mp hc).le.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hlong.le) hε.le))
  have hcoord := measure_clippedWalkCost_ge_le hPF hF hM path hp (ε * N)
  rw [hlen] at hcoord
  have heq : -(ε * N) / (M : ℝ) = -ε * N / M := by ring
  rw [heq] at hcoord
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    (add_le_add hcoord (by simpa only [Nat.cast_add, Nat.cast_one] using hcheap (N + 1) (by omega))))

theorem integral_restrictedClippedTime_sub_le {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F)
    (M : ℝ≥0) (z : ℤ × ℤ) (N : ℕ) (hN : l1Dist 0 (Bridge.toVertex z) ≤ N) :
    0 ≤ (∫ ω, restrictedClippedTime M z N hN ω ∂P) - meanClippedPassageTime P M z ∧
      (∫ ω, restrictedClippedTime M z N hN ω ∂P) - meanClippedPassageTime P M z ≤
        (M : ℝ) * latticeL1 z * P.real
          {ω | restrictedClippedTime M z N hN ω ≠ (passageTime (clipConfig M ω) 0 z : ℝ)} := by
  let A : Set Config :=
    {ω | restrictedClippedTime M z N hN ω ≠ (passageTime (clipConfig M ω) 0 z : ℝ)}
  have hAm : MeasurableSet A :=
    (measurableSet_eq_fun (measurable_restrictedClippedTime M z N hN)
      ((AhlbergHoffman.Shape.measurable_passageTime_real 0 z).comp (measurable_clipConfig M))).compl
  have hI := integrable_restrictedClippedTime (P := P) M z N hN
  have hT := integrable_clipped_passageTime hPF hF M 0 z
  have hid : (∫ ω, restrictedClippedTime M z N hN ω ∂P) - meanClippedPassageTime P M z =
      ∫ ω, restrictedClippedTime M z N hN ω - (passageTime (clipConfig M ω) 0 z : ℝ) ∂P :=
    (integral_sub hI hT).symm
  rw [hid]
  refine ⟨integral_nonneg (fun ω => sub_nonneg.mpr (clipped_passageTime_le_restricted M z N hN ω)), ?_⟩
  calc
    _ ≤ ∫ ω, A.indicator (fun _ => (M : ℝ) * latticeL1 z) ω ∂P := by
      apply integral_mono (hI.sub hT) ((integrable_const _).indicator hAm)
      intro ω
      change restrictedClippedTime M z N hN ω - (passageTime (clipConfig M ω) 0 z : ℝ) ≤ _
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        exact (sub_le_self _ (NNReal.coe_nonneg _)).trans (restrictedClippedTime_le_length_mul M z N hN ω)
      · rw [Set.indicator_of_notMem hω]
        have heq : restrictedClippedTime M z N hN ω = (passageTime (clipConfig M ω) 0 z : ℝ) :=
          not_not.mp hω
        rw [heq, sub_self]
    _ = _ := by rw [integral_indicator_const _ hAm, smul_eq_mul, mul_comm]

end AhlbergHoffman.Strict.MI
