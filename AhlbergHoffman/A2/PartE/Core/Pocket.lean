/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core.Contour
public import AhlbergHoffman.Infra.Planar.Line

/-!
# The pocket curves `Λ_m` (cell form)

Definitions for the pocket curves of the crossing system and of the contour bigeodesic theorem.

The curve `Λ_m = (g_m^+)⁻¹ ∪ ẽ_m ∪ g_m^-` is oriented from `e^+` through the crossed edge
`ẽ_m = (x̃_m^-, x̃_m^+)` to `e^-`. In the cell form `ẽ_m` is a lattice edge, so `Λ_m` is the
two-sided lattice path `pocketLine D G ξ m`: `k ↦ g_m^-(k)` for `k ≥ 0` and `k ↦ g_m^+(-k-1)` for `k < 0`. Its two
sides are those of the planar infrastructure (`Planar.IsLeftOf`, `Planar.IsRightOf`: a vertex off the line joined
by a walk avoiding the line to a left, resp. right, neighbour of the line). The pocket `W_m` is the domain on the
right of `Λ_m` and `U_m` the domain on its left; their lattice vertices are `pocketVertices` and
`outerVertices`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux

variable (D : VarData) (G : ContourField)

/-- The curve `Λ_m = (g_m^+)⁻¹ ∪ ẽ_m ∪ g_m^-`, oriented from `e^+` through `ẽ_m` to `e^-`, as a
two-sided lattice path: `g_m^-(k)` at `k ≥ 0` (`g_m^-(0) = x̃_m^-`) and `g_m^+(-k-1)` at `k < 0`
(`g_m^+(0) = x̃_m^+` at `k = -1`). -/
noncomputable def pocketLine (ξ : CrossState D) (m : ℤ) : ℤ → Vertex :=
  fun k => if 0 ≤ k then leftRay D G ξ m k.toNat else rightRay D G ξ m (-k - 1).toNat

/-- The lattice vertices of the pocket `W_m`: the vertices to the right of `Λ_m`. -/
def pocketVertices (ξ : CrossState D) (m : ℤ) : Set Vertex :=
  {z | Planar.IsRightOf (pocketLine D G ξ m) z}

/-- The lattice vertices of the domain `U_m = ℝ² \ (Λ_m ∪ W_m)`: the vertices to the left of
`Λ_m`. -/
def outerVertices (ξ : CrossState D) (m : ℤ) : Set Vertex :=
  {z | Planar.IsLeftOf (pocketLine D G ξ m) z}

theorem pocketLine_nonneg (ξ : CrossState D) (m : ℤ) {k : ℤ} (hk : 0 ≤ k) :
    pocketLine D G ξ m k = leftRay D G ξ m k.toNat := by
  simp [pocketLine, hk]

theorem pocketLine_neg (ξ : CrossState D) (m : ℤ) {k : ℤ} (hk : k < 0) :
    pocketLine D G ξ m k = rightRay D G ξ m (-k - 1).toNat := by
  simp [pocketLine, not_le.2 hk]

theorem pocketLine_zero (ξ : CrossState D) (m : ℤ) : pocketLine D G ξ m 0 = xMinus D ξ m := by
  simp [pocketLine, leftRay, fieldRay_zero]

theorem pocketLine_neg_one (ξ : CrossState D) (m : ℤ) : pocketLine D G ξ m (-1) = xPlus D ξ m := by
  simp [pocketLine, rightRay, fieldRay_zero]

end AhlbergHoffman.A2.PartE
