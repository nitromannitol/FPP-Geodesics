/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Frames

/-! # The shared (A,B) frame

Reuses the inverse
shear, also used by the sloped frame of the primary construction. No second linear
equivalence is constructed. The extraction interface defaults to this same frame.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Integrator

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- Coordinates in the two actual road directions A and B. -/
abbrev abFrame (g : RoadGeometry f) : Plane ≃L[ℝ] (Fin 2 → ℝ) :=
  Deterministic.Slots.networkFrame g

theorem abFrame_directionA (g : RoadGeometry f) :
    abFrame g (Roads.directionA g) = Pi.single 0 1 :=
  Deterministic.Slots.networkFrame_directionA g

theorem abFrame_directionB (g : RoadGeometry f) :
    abFrame g (Roads.directionB g) = Pi.single 1 1 :=
  Deterministic.Slots.networkFrame_directionB g

theorem abFrame_zero (g : RoadGeometry f) (x : Plane) :
    abFrame g x 0 = (g.frame x 0 - (g.s : ℝ) * g.frame x 1) / (1 - (g.s : ℝ)^2) := by
  change (1 - (g.s : ℝ)^2)⁻¹ * (g.frame x 0 + (-(g.s : ℝ)) * g.frame x 1) = _
  rw [div_eq_mul_inv]
  ring

theorem abFrame_one (g : RoadGeometry f) (x : Plane) :
    abFrame g x 1 = (g.frame x 1 - (g.s : ℝ) * g.frame x 0) / (1 - (g.s : ℝ)^2) := by
  change (1 - (g.s : ℝ)^2)⁻¹ * ((-(g.s : ℝ)) * g.frame x 0 + g.frame x 1) = _
  rw [div_eq_mul_inv]
  ring

theorem norm_abFrame_le_two (g : RoadGeometry f) (x : Plane) :
    ‖abFrame g x‖ ≤ 2 * ‖g.frame x‖ :=
  Deterministic.Slots.norm_networkFrame_le_two g x

end AhlbergHoffman.Strict.R415.Integrator
