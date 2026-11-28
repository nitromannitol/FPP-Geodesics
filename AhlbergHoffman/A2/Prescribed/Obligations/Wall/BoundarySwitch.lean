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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.StaircaseLine
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.SideDistance
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.AlternatingWalks
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.BoundarySwitchAux

/-!
# The boundary switch inequality
Part II, (3.1).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The boundary switch inequality** (Part II, (3.1)). On a metric configuration, for the
intrinsic passage distance `D` of either closed side of a staircase and any four boundary vertices
`ℓ a, ℓ b, ℓ c, ℓ d` with `a ≤ b ≤ c ≤ d`: `D(a, c) + D(b, d) ≥ D(a, d) + D(b, c)`. -/
theorem sideDist_four_point (ω : Config) (hω : IsMetricConfig ω) (x : ℤ × ℤ) (w : List (ℤ × ℤ))
    (hw : IsPeriodWord w) (S : Set (ℤ × ℤ))
    (hS : S = closedLeftSide (staircaseLine x w) ∨ S = closedRightSide (staircaseLine x w))
    {a b c d : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    sideDist ω S (staircaseLine x w a) (staircaseLine x w d) +
        sideDist ω S (staircaseLine x w b) (staircaseLine x w c) ≤
      sideDist ω S (staircaseLine x w a) (staircaseLine x w c) +
        sideDist ω S (staircaseLine x w b) (staircaseLine x w d) := by
  obtain ⟨hline, -, hchord, hcf⟩ := staircaseLine_isLine x w hw
  have hmem : ∀ n, staircaseLine x w n ∈ S := by
    intro n
    rcases hS with rfl | rfl
    · exact apply_mem_closedLeftSide _ n
    · exact apply_mem_closedRightSide _ n
  have hadj : ∀ n, grid.Adj (staircaseLine x w n) (staircaseLine x w (n + 1)) := by
    intro n
    rw [AhlbergHoffman.Glue.grid_eq_squareLattice]
    exact hline.adj n
  obtain ⟨hatt, htri, hsymm⟩ := sideDist_attained_triangle ω hω S
  rcases hab.eq_or_lt with rfl | hab
  · exact le_of_eq (add_comm _ _)
  rcases hbc.eq_or_lt with rfl | hbc
  · rw [sideDist_self ω (hmem b), add_zero]
    exact htri _ (staircaseLine x w b) _
  rcases hcd.eq_or_lt with rfl | hcd
  · exact le_rfl
  have hwalk : ∀ m n : ℤ, m ≤ n →
      ∃ p : grid.Walk (staircaseLine x w m) (staircaseLine x w n), ∀ v ∈ p.support, v ∈ S := by
    intro m n hmn
    obtain ⟨p, hp⟩ := boundarySwitch_exists_walk_along hadj hmn
    refine ⟨p, fun v hv => ?_⟩
    obtain ⟨k, rfl⟩ := hp v hv
    exact hmem k
  obtain ⟨P, hPS, hPc⟩ := hatt _ _ (hwalk a c (hab.trans hbc).le)
  obtain ⟨Q, hQS, hQc⟩ := hatt _ _ (hwalk b d (hbc.trans hcd).le)
  obtain ⟨v, hvP, hvQ⟩ := exists_mem_support_of_alternating (staircaseLine x w) hline hcf hchord S hS
    hab hbc hcd P Q hPS hQS
  rw [← hPc, ← hQc]
  exact boundarySwitch_sideDist_swap_le ω S P Q hPS hQS hvP hvQ

end AhlbergHoffman.A2.Prescribed
