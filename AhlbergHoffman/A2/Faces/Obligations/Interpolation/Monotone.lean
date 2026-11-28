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
public import AhlbergHoffman.A2.Faces.Obligations.Interpolation.MonotoneAux

/-!
# Endpoint values and monotone differences of the interpolations
Part II, Section 5.1 (endpoint values, interior winners and monotone differences of the interpolations).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Endpoint values and monotone differences of the interpolations** (Part II, Section 5.1). For
potentials `f, g` dominated on the bond `xy`, the difference of their interpolations is monotone (nondecreasing or
nonincreasing) on the bond, its total variation is the absolute difference of its endpoint values, and each
interpolation is `T(x, y)`-Lipschitz in the step parameter. -/
theorem stepFn_sub_monotone (ω : Config) (f g : ℤ × ℤ → ℝ) (x y : ℤ × ℤ)
    (hf : |f x - f y| ≤ (passageTime ω x y : ℝ)) (hg : |g x - g y| ≤ (passageTime ω x y : ℝ)) :
    (Monotone (fun t : ℝ => stepFn ω f x y t - stepFn ω g x y t) ∨
        Antitone (fun t : ℝ => stepFn ω f x y t - stepFn ω g x y t)) ∧
      (∫ t in (0 : ℝ)..1, |deriv (fun t : ℝ => stepFn ω f x y t - stepFn ω g x y t) t|) =
        |(f y - g y) - (f x - g x)| ∧
      ∀ s t : ℝ, |stepFn ω f x y t - stepFn ω f x y s| ≤ (passageTime ω x y : ℝ) * |t - s| := by
  have hD : (0 : ℝ) ≤ (passageTime ω x y : ℝ) := NNReal.coe_nonneg _
  have hlip : ∀ (φ : ℤ × ℤ → ℝ) (s t : ℝ),
      |stepFn ω φ x y t - stepFn ω φ x y s| ≤ (passageTime ω x y : ℝ) * |t - s| :=
    fun φ s t => monotoneAux_abs_bondPath_sub_le hD s t
  have hmono :
      Monotone (fun t : ℝ => stepFn ω f x y t - stepFn ω g x y t) ∨
        Antitone (fun t : ℝ => stepFn ω f x y t - stepFn ω g x y t) :=
    monotoneAux_bondPath_sub_monotone_or_antitone (f x) (f y) (g x) (g y) hD
  refine ⟨hmono, ?_, fun s t => hlip f s t⟩
  have hK : LipschitzWith (2 * passageTime ω x y)
      (fun t : ℝ => stepFn ω f x y t - stepFn ω g x y t) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq]
    have h1 := hlip f t s
    have h2 := hlip g t s
    have h3 : |(stepFn ω f x y s - stepFn ω g x y s) - (stepFn ω f x y t - stepFn ω g x y t)| ≤
        |stepFn ω f x y s - stepFn ω f x y t| + |stepFn ω g x y s - stepFn ω g x y t| := by
      rw [show (stepFn ω f x y s - stepFn ω g x y s) - (stepFn ω f x y t - stepFn ω g x y t) =
        (stepFn ω f x y s - stepFn ω f x y t) - (stepFn ω g x y s - stepFn ω g x y t) by ring]
      exact abs_sub _ _
    push_cast
    nlinarith [h1, h2, h3, abs_sub_comm s t]
  rw [monotoneAux_integral_abs_deriv hK hmono, stepFn_zero hf, stepFn_one hf, stepFn_zero hg,
    stepFn_one hg]

end AhlbergHoffman.A2.Faces
