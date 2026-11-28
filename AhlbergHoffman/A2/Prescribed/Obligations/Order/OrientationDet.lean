/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.OrientationDetAux

/-!
# Positive determinant gives the counterclockwise order of slopes
Part III, Lemma 3.1 and Sections 3 and 5.3 (lem:quad, orientation sign: three extreme slopes are non-collinear and the sign of the determinant is the orientation on the dual circle).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Positive determinant gives the counterclockwise order of slopes** (Part III, Lemma 3.1 and Sections 3 and 5.3). For three pairwise
distinct extreme points `r₀, r₁, r₂` of the dual ball, if the determinant of `(n₁ - n₀, n₂ - n₀)` in the normal
coordinates `n_r = (r(e₁), r(e₂))` is nonnegative, then `r₀, r₁, r₂` are in strict counterclockwise order on the dual
circle. (Three extreme points are never collinear, so the determinant is in fact positive.) -/
theorem slopeCCW_of_det_nonneg (μ : PlaneNorm) (r₀ r₁ r₂ : Plane →L[ℝ] ℝ)
    (h₀ : r₀ ∈ extremeSlopes μ) (h₁ : r₁ ∈ extremeSlopes μ) (h₂ : r₂ ∈ extremeSlopes μ)
    (h₀₁ : r₀ ≠ r₁) (h₁₂ : r₁ ≠ r₂) (h₀₂ : r₀ ≠ r₂)
    (hdet : 0 ≤ (r₁ (toPlane (1, 0)) - r₀ (toPlane (1, 0))) * (r₂ (toPlane (0, 1)) - r₀ (toPlane (0, 1))) -
      (r₁ (toPlane (0, 1)) - r₀ (toPlane (0, 1))) * (r₂ (toPlane (1, 0)) - r₀ (toPlane (1, 0)))) :
    SlopeCCW r₀ r₁ r₂ := by
  have k₀ : r₀ ∈ dualBall μ := h₀.1
  have k₁ : r₁ ∈ dualBall μ := h₁.1
  have k₂ : r₂ ∈ dualBall μ := h₂.1
  have n₀ : r₀ ≠ 0 := orientDet_ne_zero μ h₀ k₁ h₀₁.symm
  have n₁ : r₁ ≠ 0 := orientDet_ne_zero μ h₁ k₀ h₀₁
  have n₂ : r₂ ≠ 0 := orientDet_ne_zero μ h₂ k₀ h₀₂
  have hD0 : 0 ≤ PartA.complexDet (PartA.slopeNormal r₀) (PartA.slopeNormal r₁) +
      PartA.complexDet (PartA.slopeNormal r₁) (PartA.slopeNormal r₂) +
      PartA.complexDet (PartA.slopeNormal r₂) (PartA.slopeNormal r₀) := by
    refine hdet.trans_eq ?_
    simp only [PartA.complexDet, PartA.slopeNormal]
    ring
  have hDne : PartA.complexDet (PartA.slopeNormal r₀) (PartA.slopeNormal r₁) +
      PartA.complexDet (PartA.slopeNormal r₁) (PartA.slopeNormal r₂) +
      PartA.complexDet (PartA.slopeNormal r₂) (PartA.slopeNormal r₀) ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := orientDet_exists_collinear h₀₁ (c := r₂) (by
      simp only [PartA.complexDet, PartA.slopeNormal] at h0
      linear_combination h0)
    exact orientDet_not_collinear μ h₀ h₁ h₂ h₁₂ h₀₂ ht
  have hD := lt_of_le_of_ne hD0 (Ne.symm hDne)
  set p := PartA.complexDet (PartA.slopeNormal r₀) (PartA.slopeNormal r₁) with hp
  set q := PartA.complexDet (PartA.slopeNormal r₁) (PartA.slopeNormal r₂) with hq
  set s := PartA.complexDet (PartA.slopeNormal r₂) (PartA.slopeNormal r₀) with hs
  have hL₁ : ¬ (p ≤ 0 ∧ q ≤ 0) := fun h => orientDet_not_two_nonpos μ k₀ h₁ k₂ n₁ h.1 h.2 hD
  have hL₂ : ¬ (q ≤ 0 ∧ s ≤ 0) := fun h =>
    orientDet_not_two_nonpos μ k₁ h₂ k₀ n₂ h.1 h.2 (by linarith)
  have hL₃ : ¬ (s ≤ 0 ∧ p ≤ 0) := fun h =>
    orientDet_not_two_nonpos μ k₂ h₀ k₁ n₀ h.1 h.2 (by linarith)
  have z₀ := orientDet_slopeNormal_ne_zero n₀
  have z₁ := orientDet_slopeNormal_ne_zero n₁
  have z₂ := orientDet_slopeNormal_ne_zero n₂
  change ArgCCW (PartA.slopeNormal r₀) (PartA.slopeNormal r₁) (PartA.slopeNormal r₂)
  by_cases hpp : 0 < p
  · by_cases hqq : 0 < q
    · exact PartA.argCCW_of_pos_dets z₀ z₁ z₂ hpp hqq
        (fun t ht => orientDet_normal_ne_pos_mul μ h₀ h₂ h₀₂ ht)
    · have hss : 0 < s := lt_of_not_ge fun hs' => hL₂ ⟨not_lt.mp hqq, hs'⟩
      exact (PartA.argCCW_of_pos_dets z₂ z₀ z₁ hss hpp
        (fun t ht => orientDet_normal_ne_pos_mul μ h₂ h₁ h₁₂.symm ht)).rotate
  · have hqq : 0 < q := lt_of_not_ge fun hq' => hL₁ ⟨not_lt.mp hpp, hq'⟩
    have hss : 0 < s := lt_of_not_ge fun hs' => hL₃ ⟨hs', not_lt.mp hpp⟩
    exact (PartA.argCCW_of_pos_dets z₁ z₂ z₀ hqq hss
      (fun t ht => orientDet_normal_ne_pos_mul μ h₁ h₀ h₀₁.symm ht)).rotate.rotate

end AhlbergHoffman.A2.Prescribed
