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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.SideStationaryAux

/-!
# Side distances are measurable, covariant and integrable
Part II, Section 3.1 ("the variables V_{i,m} are stationary in i"; one period has integrable cost by (ii)).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Side distances are measurable, covariant and integrable** (Part II, Section 3.1). (i) For
every set `S` and sites `a, b` the map `ω ↦ D_S(a, b)` is measurable. (ii) For the closed left or right side of a
staircase, `D` is covariant: the side distance for the shifted weights `θ_z ω` is the side distance for `ω` of the
shifted staircase (`x ↦ x + z`) between the shifted endpoints. (iii) For a period word, `D` between two vertices of the
staircase has finite expectation. -/
theorem sideDist_measurable_covariant_integrable (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    (∀ (S : Set (ℤ × ℤ)) (a b : ℤ × ℤ), Measurable fun ω => sideDist ω S a b) ∧
      (∀ (z x : ℤ × ℤ) (w : List (ℤ × ℤ)) (ω : Config) (a b : ℤ × ℤ),
        sideDist (latticeShift z ω) (closedLeftSide (staircaseLine x w)) a b =
            sideDist ω (closedLeftSide (staircaseLine (x + z) w)) (a + z) (b + z) ∧
          sideDist (latticeShift z ω) (closedRightSide (staircaseLine x w)) a b =
            sideDist ω (closedRightSide (staircaseLine (x + z) w)) (a + z) (b + z)) ∧
      (∀ (x : ℤ × ℤ) (w : List (ℤ × ℤ)), IsPeriodWord w → ∀ m n : ℤ,
        ∫⁻ ω, sideDist ω (closedLeftSide (staircaseLine x w)) (staircaseLine x w m)
            (staircaseLine x w n) ∂P < ⊤ ∧
          ∫⁻ ω, sideDist ω (closedRightSide (staircaseLine x w)) (staircaseLine x w m)
            (staircaseLine x w n) ∂P < ⊤) := by
  refine ⟨sideStat_measurable_sideDist, ?_, ?_⟩
  · intro z x w ω a b
    constructor
    · rw [sideStat_closedLeftSide_eq x z w, sideStat_sideDist_latticeShift]
    · rw [sideStat_closedRightSide_eq x z w, sideStat_sideDist_latticeShift]
  · intro x w hw m n
    exact sideStat_lintegral_sideDist_lt_top P hP x w hw m n

end AhlbergHoffman.A2.Prescribed
