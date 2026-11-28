/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.A2.PartA.NonAlternationAux
public import AhlbergHoffman.Infra.Shape.Radial

/-!
# The cancellation step of the radial limit
Part II, Section 3.2 (cancel the actual suffix from the hit h and use (3.2): Delta_z(p,x) >= T(w,h) - T(c,h) - T(p,w) - T(x,c)).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The cancellation step of the radial limit** (Part II, Section 3.2 and (3.3)). Suppose the halfwall inequality (3.2) holds at the
site `c` for the staircase `ℓ = staircaseLine c w` with constant `M`. If a geodesic from `p` to `z` visits the vertex
`ℓ m`, then for every `i`,
`T(p, z) - T(x, z) ≥ (1 - η) T(ℓ(-i), c) - M - T(p, ℓ(-i)) - T(x, c)`. -/
theorem radial_difference_lower_bound (ω : Config) (c : ℤ × ℤ) (w : List (ℤ × ℤ)) (η M : ℝ)
    (hM : ∀ i n : ℕ, (1 - η) * (passageTime ω (staircaseLine c w (-(i : ℤ))) c : ℝ) - M ≤
      (passageTime ω (staircaseLine c w (-(i : ℤ))) (staircaseLine c w n) : ℝ) -
        passageTime ω c (staircaseLine c w n))
    (x p z : ℤ × ℤ) (Γ : grid.Walk p z) (hΓ : IsGeodesic ω Γ) (m : ℕ)
    (hm : staircaseLine c w m ∈ Γ.support) (i : ℕ) :
    (1 - η) * (passageTime ω (staircaseLine c w (-(i : ℤ))) c : ℝ) - M -
        passageTime ω p (staircaseLine c w (-(i : ℤ))) - passageTime ω x c ≤
      (passageTime ω p z : ℝ) - passageTime ω x z := by
  have hsum := PartA.passageTime_add_of_mem_support Γ hΓ hm
  have h1 : (passageTime ω x (staircaseLine c w m) : ℝ) ≤
      passageTime ω x c + passageTime ω c (staircaseLine c w m) := by
    exact_mod_cast Shape.passageTime_triangle ω x c (staircaseLine c w m)
  have h2 : (passageTime ω x z : ℝ) ≤
      passageTime ω x (staircaseLine c w m) + passageTime ω (staircaseLine c w m) z := by
    exact_mod_cast Shape.passageTime_triangle ω x (staircaseLine c w m) z
  have h3 : (passageTime ω (staircaseLine c w (-(i : ℤ))) (staircaseLine c w m) : ℝ) ≤
      passageTime ω (staircaseLine c w (-(i : ℤ))) p +
        passageTime ω p (staircaseLine c w m) := by
    exact_mod_cast Shape.passageTime_triangle ω (staircaseLine c w (-(i : ℤ))) p
      (staircaseLine c w m)
  have h4 : (passageTime ω (staircaseLine c w (-(i : ℤ))) p : ℝ) =
      passageTime ω p (staircaseLine c w (-(i : ℤ))) := by
    exact_mod_cast Shape.passageTime_symm ω (staircaseLine c w (-(i : ℤ))) p
  have h5 := hM i m
  linarith only [hsum, h1, h2, h3, h4, h5]

end AhlbergHoffman.A2.Prescribed
