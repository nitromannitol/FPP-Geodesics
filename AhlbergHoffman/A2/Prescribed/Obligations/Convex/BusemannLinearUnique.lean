/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Uniqueness of the linear asymptote
Part III, Section 4.3 (the two coordinate evaluations determine the asymptote uniquely).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Uniqueness of the linear asymptote** (Part III, Section 4.3). A Busemann function has at most one
linear asymptote. -/
theorem busemannLinearTo_unique (ω : Config) (g : ℕ → ℤ × ℤ) (ρ ρ' : Plane →L[ℝ] ℝ)
    (h : BusemannLinearTo ω g ρ) (h' : BusemannLinearTo ω g ρ') : ρ = ρ' := by
  obtain ⟨B, hB, hBρ⟩ := h
  obtain ⟨C, hC, hCρ'⟩ := h'
  have hBC : B = C := R418.isBusemann_unique hB hC
  rw [hBC] at hBρ
  exact AhlbergHoffman.A2.PartA.linear_eq_of_asympLinearTo hBρ hCρ'

end AhlbergHoffman.A2.Prescribed
