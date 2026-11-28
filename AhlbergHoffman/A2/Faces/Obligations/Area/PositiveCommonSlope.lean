/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Obligations.Area.PositiveCommonSlopeAuxMain

/-!
# A face with three strict colours, condition (b)
Part II, Section 5.3 (subsec:positive, condition (b)).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **A face with three strict colours, condition (b)** (Part II, Section 5.3). On a configuration
with rooted shape `μ`, for three distinct represented ends whose Busemann functions are all linear to one supporting
form `r`, some unit face has positive area of offsets giving three strict colours. -/
theorem exists_faceArea_pos_of_common_slope (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (Ha Hb Hd : ℤ × ℤ → ℕ → ℤ × ℤ) (Ba Bb Bd : ℤ × ℤ → ℤ × ℤ → ℝ) (ha : IsRepresentedEnd ω Ha)
    (hb : IsRepresentedEnd ω Hb) (hd : IsRepresentedEnd ω Hd) (hBa : IsBusemann ω (Ha 0) Ba)
    (hBb : IsBusemann ω (Hb 0) Bb) (hBd : IsBusemann ω (Hd 0) Bd) (hab : ¬ Coalesce (Ha 0) (Hb 0))
    (hbd : ¬ Coalesce (Hb 0) (Hd 0)) (had : ¬ Coalesce (Ha 0) (Hd 0)) (r : Plane →L[ℝ] ℝ)
    (hr : IsSupporting μ r) (hla : BusemannLinearTo ω (Ha 0) r) (hlb : BusemannLinearTo ω (Hb 0) r)
    (hld : BusemannLinearTo ω (Hd 0) r) :
    ∃ c : ℤ × ℤ, 0 < faceArea (Ba 0) (Bb 0) (Bd 0) (unitFace c) := by
  have hH : ∀ i : Fin 3, IsRepresentedEnd ω (![Ha, Hb, Hd] i) := by
    intro i
    fin_cases i
    exacts [ha, hb, hd]
  have hB : ∀ i : Fin 3, IsBusemann ω (![Ha, Hb, Hd] i 0) (![Ba, Bb, Bd] i) := by
    intro i
    fin_cases i
    exacts [hBa, hBb, hBd]
  have hne : ∀ i j : Fin 3, i ≠ j → ¬ Coalesce (![Ha, Hb, Hd] i 0) (![Ha, Hb, Hd] j 0) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hab
    · exact had
    · exact fun hc => hab (commonSlopeAux_coalesce_symm hc)
    · exact absurd rfl hij
    · exact hbd
    · exact fun hc => had (commonSlopeAux_coalesce_symm hc)
    · exact fun hc => hbd (commonSlopeAux_coalesce_symm hc)
    · exact absurd rfl hij
  have hlin : ∀ i : Fin 3, Tendsto (fun y : ℤ × ℤ =>
      |![Ba, Bb, Bd] i 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
    intro i
    fin_cases i
    · exact commonSlopeAux_linear hBa hla
    · exact commonSlopeAux_linear hBb hlb
    · exact commonSlopeAux_linear hBd hld
  exact commonSlopeAux_main μ ω hω ![Ha, Hb, Hd] ![Ba, Bb, Bd] hH hB hne r hr hlin

end AhlbergHoffman.A2.Faces
