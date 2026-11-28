/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differentiability.LocalShapeMeanAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.LocalShapeMeanAuxTail
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.ShapeInProbability
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.PassageTimeSecondMoment

/-! # Bounds used in the local mean shape estimate -/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.LocalShapeMeanAux

theorem column_error_le_quadratic (μ : PlaneNorm) (A : ℤ × ℤ) (c y₁ y₂ : ℤ)
    (L b s : ℝ) (hL : 0 < L) (hb : 0 ≤ b) (hs : 0 < s)
    (hμb : ∀ y ∈ Finset.Icc y₁ y₂, μ.1 (toPlane ((c, y) - A)) ≤ b * s) (ω : Config) :
    (⨆ y ∈ Finset.Icc y₁ y₂,
      ENNReal.ofReal |(passageTime ω A (c, y) : ℝ) - μ.1 (toPlane ((c, y) - A))|) ≤
      ENNReal.ofReal ((L + b) * s) + ENNReal.ofReal (L * s)⁻¹ *
        (⨆ y ∈ Finset.Icc y₁ y₂, (passageTime ω A (c, y) : ℝ≥0∞)) ^ 2 := by
  refine iSup_le fun y ↦ iSup_le fun hy ↦ ?_
  have ht : 0 ≤ (passageTime ω A (c, y) : ℝ) := NNReal.coe_nonneg _
  have hm : 0 ≤ μ.1 (toPlane ((c, y) - A)) := apply_nonneg μ.1 _
  have ha : 0 < L * s := mul_pos hL hs
  have hreal : |(passageTime ω A (c, y) : ℝ) - μ.1 (toPlane ((c, y) - A))| ≤
      (L + b) * s + (L * s)⁻¹ * (passageTime ω A (c, y) : ℝ) ^ 2 := by
    have habs := abs_sub (passageTime ω A (c, y) : ℝ) (μ.1 (toPlane ((c, y) - A)))
    rw [abs_of_nonneg ht, abs_of_nonneg hm] at habs
    have hquad := le_threshold_add_sq (passageTime ω A (c, y) : ℝ) (L * s) ha
    have hbound := hμb y hy
    linarith
  calc
    _ ≤ ENNReal.ofReal ((L + b) * s + (L * s)⁻¹ * (passageTime ω A (c, y) : ℝ) ^ 2) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((L + b) * s) + ENNReal.ofReal (L * s)⁻¹ *
        (passageTime ω A (c, y) : ℝ≥0∞) ^ 2 := by
      rw [ENNReal.ofReal_add (mul_nonneg (add_nonneg hL.le hb) hs.le)
        (mul_nonneg (inv_nonneg.mpr ha.le) (sq_nonneg _)),
        ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), ENNReal.ofReal_pow ht,
        ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := by
      gcongr
      exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)

theorem column_second_moment_scaled (P : Measure Config) [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hiid : IsIIDWeights P F)
    (hI : (∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P) ≠ ∞)
    (A : ℤ × ℤ) (c y₁ y₂ : ℤ) (R s : ℝ) (hRs : 0 ≤ R * s)
    (hlen : (((c - A.1).natAbs + (y₁ - A.2).natAbs + (y₂ - y₁).toNat : ℕ) : ℝ) ≤ R * s) :
    ∫⁻ ω, (⨆ y ∈ Finset.Icc y₁ y₂, (passageTime ω A (c, y) : ℝ≥0∞)) ^ 2 ∂P ≤
      ENNReal.ofReal ((9 ^ 6 : ℝ) * (∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P).toReal * R ^ 2 * s ^ 2) := by
  have hn : (((c - A.1).natAbs + (y₁ - A.2).natAbs + (y₂ - y₁).toNat : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (R * s) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hlen
  calc
    _ ≤ 9 ^ 6 * (∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P) *
        (((c - A.1).natAbs + (y₁ - A.2).natAbs + (y₂ - y₁).toNat : ℕ) : ℝ≥0∞) ^ 2 :=
      lintegral_sq_iSup_passageTime_le P hiid A c y₁ y₂
    _ ≤ 9 ^ 6 * (∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P) * ENNReal.ofReal (R * s) ^ 2 := by
      gcongr
    _ = ENNReal.ofReal ((9 ^ 6 : ℝ) *
        (∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P).toReal * (R * s) ^ 2) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 9 ^ 6),
        ENNReal.ofReal_toReal hI, ENNReal.ofReal_pow hRs]
      norm_num
    _ = _ := by
      congr 1
      ring

end AhlbergHoffman.Ordinary.LocalShapeMeanAux
