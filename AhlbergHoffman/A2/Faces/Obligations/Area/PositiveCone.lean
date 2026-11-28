/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.A2.Faces.Obligations.Area.PositiveConeAux

/-!
# A face with three strict colors of positive area, cone form
Part II, Section 5.1; Part IV, Section 4 (subsec:positive: three ends of one group, exterior end E, cone C of eq:cone-positive).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **A face with three strict colors of positive area, cone form** (Part II, Section 5.1; Part IV, Section 4,
subsec:positive, with the exterior end the opposite arm of the line supplying one of the three ends). On a metric configuration let `a, b, c` be represented
ends with Busemann functions, in the circular order `a, b, c, E` with an exterior ray `E`; let `C` be a closed convex cone on
which a linear form is positive away from `0`, containing the accumulation directions of `a` and `b` in its interior, such
that `E` has an accumulation direction outside `C` and the Busemann function of `c` is positive far out in every translate
of `C` (`eq:cone-positive`). Then some unit face has positive area of offsets giving three strict colors. -/
theorem exists_faceArea_pos_of_cone (ω : Config) (hω : IsMetricConfig ω)
    (Ha Hb Hc : ℤ × ℤ → ℕ → ℤ × ℤ) (Ba Bb Bc : ℤ × ℤ → ℤ × ℤ → ℝ)
    (ha : IsRepresentedEnd ω Ha) (hb : IsRepresentedEnd ω Hb) (hc : IsRepresentedEnd ω Hc)
    (hBa : IsBusemann ω (Ha 0) Ba) (hBb : IsBusemann ω (Hb 0) Bb) (hBc : IsBusemann ω (Hc 0) Bc)
    (E : ℕ → ℤ × ℤ) (hE : E ∈ rays ω (E 0))
    (habc : EndsCCW (Ha 0) (Hb 0) (Hc 0)) (habE : EndsCCW (Ha 0) (Hb 0) E)
    (C : Set Plane) (hCc : IsClosed C) (hCv : Convex ℝ C) (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (ρ₀ : Plane →L[ℝ] ℝ) (hρ₀ : ∀ x ∈ C, x ≠ 0 → 0 < ρ₀ x)
    (hdA : dir (Ha 0) ⊆ interior C) (hdB : dir (Hb 0) ⊆ interior C)
    (hcpos : ∀ (w : ℤ × ℤ) (p : Plane), ∃ R : ℝ, ∀ z : ℤ × ℤ, R ≤ ‖toPlane z‖ →
      toPlane z - p ∈ C → 0 < Bc w z)
    (hEout : ∃ v ∈ dir E, v ∉ C) :
    ∃ c : ℤ × ℤ, 0 < faceArea (Ba 0) (Bb 0) (Bc 0) (unitFace c) := by
  have hH : ∀ i : Fin 3, IsRepresentedEnd ω (![Ha, Hb, Hc] i) := by
    intro i
    fin_cases i
    exacts [ha, hb, hc]
  have hB : ∀ i : Fin 3, IsBusemann ω (![Ha, Hb, Hc] i 0) (![Ba, Bb, Bc] i) := by
    intro i
    fin_cases i
    exacts [hBa, hBb, hBc]
  exact positiveConeAux_main ω hω ![Ha, Hb, Hc] ![Ba, Bb, Bc] hH hB E hE habc habE C hCc hCv hCk
    ρ₀ hρ₀ hdA hdB hcpos hEout

end AhlbergHoffman.A2.Faces
