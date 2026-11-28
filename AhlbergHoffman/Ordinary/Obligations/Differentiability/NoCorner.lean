/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.R413.Corner
public import AhlbergHoffman.R413.GoodScale
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.GoodScale
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.ChunkContradiction

/-!
# No corner

Source: Part I, Sections 3 and 6 (Sections 3-6: corner exclusion at u = (1, τ), |τ| ≤ 1).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **No corner** (Part I, Sections 3 and 6, Sections 3-6). Under the broader law, at every direction `u = (1, τ)` with
`|τ| ≤ 1` the left and right derivatives of `v ↦ μ(1, v)` at `τ` agree. -/
theorem aLeft_eq_aRight_of_broaderLaw (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (τ : ℝ) (hτ : |τ| ≤ 1) :
    R413.aLeft μ.1 τ = R413.aRight μ.1 τ := by
  by_contra hne
  have hlt : R413.aLeft μ.1 τ < R413.aRight μ.1 τ := lt_of_le_of_ne (R413.aLeft_le_aRight μ.1 τ) hne
  obtain ⟨F, hFprob, hPF, -, -⟩ := id hP
  set η : ℝ := min 1 ((R413.aRight μ.1 τ - R413.aLeft μ.1 τ) / 8) with hη
  have hηpos : 0 < η := lt_min one_pos (by linarith)
  set q₀ : ℝ≥0∞ := (((1 / 392 : ℝ≥0) ^ 16 : ℝ≥0) : ℝ≥0∞) / 2 with hq₀
  have hq₀pos : 0 < q₀ := by
    rw [hq₀]
    exact ENNReal.div_pos (by simp) (by simp)
  obtain ⟨L, s, H, hA⟩ := exists_scales_of_corner P hP μ hμ τ hτ hlt η hηpos (min_le_right _ _)
    (min_le_left _ _) q₀ hq₀pos
  refine false_of_chunkHyp_of_isIIDWeights hPF hμ H (q := 2 * q₀) ?_ fun p => ?_
  · rw [hq₀, ENNReal.mul_div_cancel (by simp) (by simp)]
  · rw [R413.famBlock, R413.pathEvent_union]
    calc P (R413.pathEvent _ ∪ R413.pathEvent _)
        ≤ P (R413.pathEvent _) + P (R413.pathEvent _) := measure_union_le _ _
      _ ≤ q₀ + q₀ := add_le_add (hA p).1 (hA p).2
      _ = 2 * q₀ := (two_mul q₀).symm

end AhlbergHoffman.Ordinary
