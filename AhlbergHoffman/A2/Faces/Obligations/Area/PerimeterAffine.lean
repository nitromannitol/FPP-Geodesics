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
public import AhlbergHoffman.A2.Faces.Obligations.Area.PerimeterAffineAux

/-!
# The polygon integral of two affine functions on `∂Q_N`
Part III, Lemma 3.1 and Sections 3 and 5.3 (lem:quad, orientation sign: the affine integral divided by N^2 is det(r_b - r_a, r_d - r_a)).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The polygon integral of two affine functions on `∂Q_N`**. For affine functions
`u = c_u + a_u x₁ + b_u x₂` and `v = c_v + a_v x₁ + b_v x₂`, the sum over the steps of the counterclockwise
perimeter of `Q_N = [0, N]²` of the integral `∫ u dv` of the linear interpolants, `u(x)(v(y) - v(x)) +
(u(y) - u(x))(v(y) - v(x))/2`, equals `N² (a_u b_v - b_u a_v)`. -/
theorem sum_perimeter_affine_eq (u v : ℤ × ℤ → ℝ) (cu au bu cv av bv : ℝ)
    (hu : ∀ x : ℤ × ℤ, u x = cu + au * x.1 + bu * x.2) (hv : ∀ x : ℤ × ℤ, v x = cv + av * x.1 + bv * x.2)
    (N : ℕ) :
    (((squarePerimeter (1, 0) N).zip ((squarePerimeter (1, 0) N).rotate 1)).map fun p =>
        u p.1 * (v p.2 - v p.1) + (u p.2 - u p.1) * (v p.2 - v p.1) / 2).sum =
      (N : ℝ) ^ 2 * (au * bv - bu * av) := by
  exact perimeterAffine_sum_eq u v cu au bu cv av bv hu hv N

end AhlbergHoffman.A2.Faces
