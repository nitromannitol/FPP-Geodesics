/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Direction.Arcs
public import AhlbergHoffman.R418.Trap.Compact
public import AhlbergHoffman.R418.Rayb.Supporting

/-!
# One crossing state forces `K ⊆ {θ, -θ}`

For a crossing state with nonzero velocity, the two phase rays at the endpoints of its crossed edge
avoid the contour and start in different components of its complement; the far-cone separation puts
their direction sets in opposite semicircles.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

open AhlbergHoffman.A2.PartB

/-- The phase-ray property at a regular level `s` and a parameter `t`. -/
def PhaseAt (B : Config → ℝ → Cocycle) (τ : Config → ℕ → ℝ) (Ga Gb : Config → Vertex → Ray)
    (ω : Config) (t s : ℝ) : Prop :=
  s ∉ Set.range (Profile B ω t) → ∀ x,
    (s < Profile B ω t x →
      ∃ g, Interior Ga Gb ω x g ∧
        TightFor ω (B ω (rightParam (closure (Set.range (τ ω))) t)) g ∧
        ∀ n, s < Profile B ω t (g n)) ∧
    (Profile B ω t x < s →
      ∃ g, Interior Ga Gb ω x g ∧
        TightFor ω (B ω (leftParam (closure (Set.range (τ ω))) t)) g ∧
        ∀ n, Profile B ω t (g n) < s)

theorem norm_unit_smul {v : Plane} (hv : v ≠ 0) : ‖(‖v‖)⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]


end AhlbergHoffman.A2.PartB.CornerFlux
