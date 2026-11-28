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
public import AhlbergHoffman.A2.Faces.Obligations.Order.QuadSeparationAux

/-!
# Strict separation of the non-diagonal pairing
Part III, Lemma 3.1 and Section 3 (lem:quad#quadrilateral, #diagonal-pairing, #strict-separation).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Strict separation of the non-diagonal pairing** (Part III, Lemma 3.1 and Section 3). Let `r₁, …, r₄` be
four distinct extreme points of the dual ball such that `{r₁, r₃} | {r₂, r₄}` is not the pairing of the diagonals of
their convex quadrilateral (that is, their counterclockwise order is neither `1, 2, 3, 4` nor `1, 4, 3, 2`). Then
some `v` and threshold `c` strictly separate the two pairs by evaluation at `v`. -/
theorem exists_separating_vector_of_extreme_quartet (μ : PlaneNorm) (r₁ r₂ r₃ r₄ : Plane →L[ℝ] ℝ)
    (h₁ : r₁ ∈ extremeSlopes μ) (h₂ : r₂ ∈ extremeSlopes μ) (h₃ : r₃ ∈ extremeSlopes μ)
    (h₄ : r₄ ∈ extremeSlopes μ) (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃) (h₁₄ : r₁ ≠ r₄) (h₂₃ : r₂ ≠ r₃)
    (_h₂₄ : r₂ ≠ r₄) (h₃₄ : r₃ ≠ r₄)
    (hnot : ¬ ((SlopeCCW r₁ r₂ r₃ ∧ SlopeCCW r₁ r₃ r₄) ∨ (SlopeCCW r₁ r₄ r₃ ∧ SlopeCCW r₁ r₃ r₂))) :
    ∃ (v : Plane) (c : ℝ), (r₁ v < c ∧ r₃ v < c ∧ c < r₂ v ∧ c < r₄ v) ∨
      (r₂ v < c ∧ r₄ v < c ∧ c < r₁ v ∧ c < r₃ v) := by
  obtain ⟨v, c, hv⟩ := A2.Prescribed.quad_separate_disjoint_segments r₁ r₂ r₃ r₄
    (A2.Prescribed.quad_segments_disjoint h₁ h₂ h₃ h₄ h₁₂ h₁₃ h₁₄ h₂₃ h₃₄ hnot)
  exact ⟨v, c, Or.inl hv⟩

end AhlbergHoffman.A2.Faces
