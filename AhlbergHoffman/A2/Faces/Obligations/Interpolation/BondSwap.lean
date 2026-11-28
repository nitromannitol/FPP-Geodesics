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
public import AhlbergHoffman.R418.Basic.Geodesic

/-!
# Reversing a bond reverses the line integral
Part II, Section 5.1 (reversal reverses the interpolation).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Reversing a bond reverses the line integral** (Part II, Section 5.1). For all potentials
`f, g` and sites `x, y`, `∫_{yx} f dg = - ∫_{xy} f dg`: the interpolation on the reversed bond is the reflection
of the interpolation on the bond. -/
theorem bondIntegral_swap (ω : Config) (f g : ℤ × ℤ → ℝ) (x y : ℤ × ℤ) :
    bondIntegral ω f g y x = - bondIntegral ω f g x y := by
  have hswap : ∀ (h : ℤ × ℤ → ℝ) (t : ℝ),
      stepFn ω h y x t = stepFn ω h x y (1 - t) := by
    intro h t
    unfold stepFn
    rw [← bondPath_symm (h x) (h y) (passageTime ω x y) (1 - t), sub_sub_cancel,
      R418.passageTime_comm ω x y]
  have hfun : stepFn ω g y x = fun t => stepFn ω g x y (1 - t) := funext (hswap g)
  have hderiv : ∀ t : ℝ, deriv (stepFn ω g y x) t = - deriv (stepFn ω g x y) (1 - t) := by
    intro t
    rw [hfun]
    exact deriv_comp_const_sub (f := stepFn ω g x y) (a := 1) (x := t)
  unfold bondIntegral
  have h1 : (∫ t in (0 : ℝ)..1, stepFn ω f y x t * deriv (stepFn ω g y x) t)
      = ∫ t in (0 : ℝ)..1, -((fun s => stepFn ω f x y s * deriv (stepFn ω g x y) s) (1 - t)) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [hswap f t, hderiv t]
    ring
  rw [h1, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun s => stepFn ω f x y s * deriv (stepFn ω g x y) s) 1]
  simp

end AhlbergHoffman.A2.Faces
