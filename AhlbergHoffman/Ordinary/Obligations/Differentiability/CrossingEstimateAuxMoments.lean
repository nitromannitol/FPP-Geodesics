/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differentiability.CrossingEstimateAuxErrors
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.PassageTimeSecondMoment
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Second moments of the maximal column errors
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.CrossingEstimateAux

/-- The largest passage time from a root to a finite set in a column. -/
def columnTime (A : ℤ × ℤ) (c : ℤ) (S : Finset ℤ) (ω : Config) : ℝ :=
  ((S.sup (fun y => passageTime ω A (c, y)) : ℝ≥0) : ℝ)

theorem columnTime_nonneg (A : ℤ × ℤ) (c : ℤ) (S : Finset ℤ) (ω : Config) :
    0 ≤ columnTime A c S ω := NNReal.coe_nonneg _

theorem measurable_columnTime (A : ℤ × ℤ) (c : ℤ) (S : Finset ℤ) :
    Measurable (columnTime A c S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    change Measurable (fun _ : Config => (0 : ℝ))
    exact measurable_const
  | @insert y S hy ih =>
    have heq : columnTime A c (insert y S) = fun ω =>
        max (passageTime ω A (c, y) : ℝ) (columnTime A c S ω) := by
      ext ω
      unfold columnTime
      rw [Finset.sup_insert]
      rfl
    rw [heq]
    exact (Shape.measurable_passageTime_real A (c, y)).max ih

theorem ofReal_columnTime (A : ℤ × ℤ) (c : ℤ) (S : Finset ℤ) (ω : Config) :
    ENNReal.ofReal (columnTime A c S ω) = ⨆ y ∈ S, (passageTime ω A (c, y) : ℝ≥0∞) := by
  unfold columnTime
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_finset_sup, Finset.sup_eq_iSup]

/-- A pointwise deterministic norm bound turns the maximal error into a time maximum plus a constant. -/
theorem columnError_le_time_add (μ : PlaneNorm) (A : ℤ × ℤ) (c : ℤ) (S : Finset ℤ)
    (K : ℝ) (hK : 0 ≤ K) (hμK : ∀ y ∈ S, μ.1 (toPlane ((c, y) - A)) ≤ K) (ω : Config) :
    columnError μ A c S ω ≤ columnTime A c S ω + K := by
  unfold columnError
  let bound : ℝ≥0 := ⟨columnTime A c S ω + K, add_nonneg (columnTime_nonneg A c S ω) hK⟩
  change _ ≤ (bound : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro y hy
  change ‖(passageTime ω A (c, y) : ℝ) - μ.1 (toPlane ((c, y) - A))‖₊ ≤ _
  apply NNReal.coe_le_coe.mp
  simp only [coe_nnnorm, Real.norm_eq_abs]
  have htime : (passageTime ω A (c, y) : ℝ) ≤ columnTime A c S ω :=
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun y => passageTime ω A (c, y)) hy)
  have hμ0 := apply_nonneg μ.1 (toPlane ((c, y) - A))
  have ht0 : (0 : ℝ) ≤ passageTime ω A (c, y) := NNReal.coe_nonneg _
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg ht0, abs_of_nonneg hμ0]
    exact add_le_add htime (hμK y hy))

/-- The second-moment predecessor controls the L² norm of the maximal passage time. -/
theorem eLpNorm_columnTime_le (P : Measure Config) [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (A : ℤ × ℤ) (c y₁ y₂ : ℤ) :
    eLpNorm (columnTime A c (Finset.Icc y₁ y₂)) 2 P ≤
      (9 ^ 6 * (∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P) *
        (((c - A.1).natAbs + (y₁ - A.2).natAbs + (y₂ - y₁).toNat : ℕ) : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (measurable_columnTime A c _).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have heq : (fun ω => ‖columnTime A c (Finset.Icc y₁ y₂) ω‖ₑ ^ (2 : ℝ)) =
      fun ω => (⨆ y ∈ Finset.Icc y₁ y₂, (passageTime ω A (c, y) : ℝ≥0∞)) ^ 2 := by
    ext ω
    rw [Real.enorm_of_nonneg (columnTime_nonneg A c _ ω), ofReal_columnTime,
      ENNReal.rpow_two]
  rw [heq]
  exact ENNReal.rpow_le_rpow (lintegral_sq_iSup_passageTime_le P hP A c y₁ y₂) (by positivity)

/-- The coefficient in the maximal passage-time L² bound is finite under the broader law. -/
theorem exists_eLpNorm_columnTime_le (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℤ × ℤ) (c y₁ y₂ : ℤ),
      eLpNorm (columnTime A c (Finset.Icc y₁ y₂)) 2 P ≤ ENNReal.ofReal
        (C * ((c - A.1).natAbs + (y₁ - A.2).natAbs + (y₂ - y₁).toNat : ℕ)) := by
  obtain ⟨F, hF, hiid⟩ := hP.exists_isIIDWeights
  let α : ℝ≥0∞ := 9 ^ 6 * ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P
  have hα : α ≠ ∞ := (ENNReal.mul_lt_top (by norm_num) hP.lintegral_sq_min_lt_top).ne
  have hroot : α ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hα
  refine ⟨(α ^ (1 / 2 : ℝ)).toReal, ENNReal.toReal_nonneg, fun A c y₁ y₂ => ?_⟩
  have h := eLpNorm_columnTime_le P hiid A c y₁ y₂
  change _ ≤ (α * _ ^ 2) ^ (1 / 2 : ℝ) at h
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul] at h
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hroot]
  simpa only [ENNReal.ofReal_natCast] using h

/-- A maximal shape error inherits the L² bound, with the deterministic norm bound added. -/
theorem eLpNorm_columnError_le (P : Measure Config) [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (μ : PlaneNorm) (A : ℤ × ℤ) (c y₁ y₂ : ℤ)
    (K : ℝ) (hK : 0 ≤ K) (hμK : ∀ y ∈ Finset.Icc y₁ y₂, μ.1 (toPlane ((c, y) - A)) ≤ K) :
    eLpNorm (columnError μ A c (Finset.Icc y₁ y₂)) 2 P ≤
      (9 ^ 6 * (∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P) *
        (((c - A.1).natAbs + (y₁ - A.2).natAbs + (y₂ - y₁).toNat : ℕ) : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal K := by
  calc
    _ ≤ eLpNorm (fun ω => columnTime A c (Finset.Icc y₁ y₂) ω + K) 2 P := by
      apply eLpNorm_mono (measurable_columnError μ A c _).aestronglyMeasurable
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (columnError_nonneg μ A c _ ω),
        Real.norm_eq_abs, abs_of_nonneg (add_nonneg (columnTime_nonneg A c _ ω) hK)]
      exact columnError_le_time_add μ A c _ K hK hμK ω
    _ ≤ eLpNorm (columnTime A c (Finset.Icc y₁ y₂)) 2 P + eLpNorm (fun _ : Config => K) 2 P :=
      eLpNorm_add_le (by norm_num)
    _ ≤ _ := add_le_add (eLpNorm_columnTime_le P hP A c y₁ y₂) (by
      rw [eLpNorm_const' K (by norm_num) (by norm_num)]
      simp only [measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg hK, le_refl])

end AhlbergHoffman.Ordinary.CrossingEstimateAux
