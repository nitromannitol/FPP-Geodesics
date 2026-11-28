/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Orbit
public import AhlbergHoffman.A2.PartB.LateAux.Curve.EndSides

/-!
# Level lines of lattice cells and pocket lines of two rays

Deterministic definitions for the planar part of the crossing system and the contour bigeodesic theorem, in the cell formulation.

* `IsLevelLine ℓ ι H`: a dual line of lattice cells `ℓ` with exit edges `ι`, crossing at each step a primal edge
  from the high set `H` to its complement, never the same directed edge twice.
* `pocketRay gp gm`: the ray `gp 0, gm 0, gm 1, …`.
* `pocketLineOfRays gp gm`: the line `gp⁻¹ ∪ {gp 0 → gm 0} ∪ gm` (the pocket curve `Λ`, indexed so
  that `Λ (-k) = gp k` and `Λ (k + 1) = gm k`).
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartE

open AhlbergHoffman.Planar
open AhlbergHoffman.A2.PartB.CornerFlux

/-- A dual line of lattice cells `ℓ` with exit edges `ι` crossing, at each step, a primal edge from the high set
`H` to its complement, never the same directed edge twice. -/
structure IsLevelLine (ℓ : ℤ → ℤ × ℤ) (ι : ℤ → Fin 4) (H : Set (ℤ × ℤ)) : Prop where
  step : ∀ k, ℓ (k + 1) = ℓ k + Contour.step (ι k)
  high : ∀ k, (Separation.dualEdge ℓ ι k).1 ∈ H
  low : ∀ k, (Separation.dualEdge ℓ ι k).2 ∉ H
  injective : Function.Injective (Separation.dualEdge ℓ ι)

/-- The ray `gp 0, gm 0, gm 1, …`. -/
def pocketRay (gp gm : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ := fun k => if k = 0 then gp 0 else gm (k - 1)

/-- The pocket line `Λ = gp⁻¹ ∪ {gp 0 → gm 0} ∪ gm`. -/
noncomputable def pocketLineOfRays (gp gm : ℕ → ℤ × ℤ) : ℤ → ℤ × ℤ := lineOfRays gp (pocketRay gp gm)

end AhlbergHoffman.A2.PartE
