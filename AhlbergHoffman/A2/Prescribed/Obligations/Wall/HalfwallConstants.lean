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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.WallExcessSublinear
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.HalfwallConstantsAux

/-!
# The halfwall inequality, constants on one event
Part II, Section 3.1 and (3.2) (the sentence "for each fixed period word and rational eta the least nonnegative integer constant is a countable distance test and translates with the staircase; all translated words and constants may be tested on one event").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The halfwall inequality, constants on one event** (Part II, Section 3.1). Almost surely, for every
site `c`, every period word `w` and every `η ∈ (0, 1)` there is a natural number `M` such that, with `ℓ = staircaseLine c w`,
`T(ℓ(-i), ℓ n) - T(c, ℓ n) ≥ (1 - η) T(ℓ(-i), c) - M` for all `i, n ≥ 0`. -/
theorem ae_halfwall (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (c : ℤ × ℤ) (w : List (ℤ × ℤ)), IsPeriodWord w → ∀ η : ℝ, 0 < η → η < 1 →
      ∃ M : ℕ, ∀ i n : ℕ, (1 - η) * (passageTime ω (staircaseLine c w (-(i : ℤ))) c : ℝ) - M ≤
        (passageTime ω (staircaseLine c w (-(i : ℤ))) (staircaseLine c w n) : ℝ) -
          passageTime ω c (staircaseLine c w n) := by
  have hQ := ae_wall_excess_sublinear P hP
  have hQc := ae_all_iff.2 fun c : ℤ × ℤ => (hP.ergodic.1 c).quasiMeasurePreserving.ae hQ
  filter_upwards [hQc, ae_isShapeConfig P hP hμ] with ω hω hshape c w hw η hη0 hη1
  exact halfwallConstants_of_shifted P hP μ ω hshape c w hw
    (fun S hS ε hε => hω c w hw S hS ε hε) η hη0 hη1

end AhlbergHoffman.A2.Prescribed
