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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.WallExcessSublinearAuxMain

/-!
# The excess on one side of a staircase is sublinear, uniformly in the terminal boundary vertex
Part II, Section 3.1 (backward Birkhoff for V_{i,m}, conditional means decreasing to zero by 2 D_0 in L^1).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The excess on one side of a staircase is sublinear, uniformly in the terminal boundary vertex** (Part II, Section 3.1). Almost surely, for every period word `w`, every closed side `S` of the staircase through `0`, and
every `ε > 0` there is a constant `C` such that for all `k` and all boundary vertices `h = ℓ n`, `n ≥ 0`, the excess
`D(w_{-k}, 0) + D(0, h) - D(w_{-k}, h)` is at most `ε k + C` (`ℓ = staircaseLine 0 w`, `w_{-k} = ℓ(-k L)`). -/
theorem ae_wall_excess_sublinear (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, ∀ (w : List (ℤ × ℤ)), IsPeriodWord w → ∀ S : Set (ℤ × ℤ),
      (S = closedLeftSide (staircaseLine 0 w) ∨ S = closedRightSide (staircaseLine 0 w)) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k n : ℕ,
        (sideDist ω S (staircaseLine 0 w (-(k : ℤ) * (w.length : ℤ))) (staircaseLine 0 w 0)).toReal +
            (sideDist ω S (staircaseLine 0 w 0) (staircaseLine 0 w n)).toReal -
            (sideDist ω S (staircaseLine 0 w (-(k : ℤ) * (w.length : ℤ)))
              (staircaseLine 0 w n)).toReal ≤ ε * k + C := by
  have hall : ∀ w : List (ℤ × ℤ), ∀ᵐ ω ∂P, IsPeriodWord w → ∀ S : Set (ℤ × ℤ),
      (S = closedLeftSide (staircaseLine 0 w) ∨ S = closedRightSide (staircaseLine 0 w)) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k n : ℕ,
        (sideDist ω S (staircaseLine 0 w (-(k : ℤ) * (w.length : ℤ))) (staircaseLine 0 w 0)).toReal +
            (sideDist ω S (staircaseLine 0 w 0) (staircaseLine 0 w n)).toReal -
            (sideDist ω S (staircaseLine 0 w (-(k : ℤ) * (w.length : ℤ)))
              (staircaseLine 0 w n)).toReal ≤ ε * k + C := by
    intro w
    by_cases hw : IsPeriodWord w
    · filter_upwards [ae_wallSub_sublinear P hP w hw _ (Or.inl rfl),
        ae_wallSub_sublinear P hP w hw _ (Or.inr rfl)] with ω hl hr _ S hS
      rcases hS with rfl | rfl
      · exact hl
      · exact hr
    · exact Filter.Eventually.of_forall fun ω h => absurd h hw
  filter_upwards [ae_all_iff.2 hall] with ω hω w hw S hS using hω w hw S hS

end AhlbergHoffman.A2.Prescribed
