/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P1.Geometry.FrameTracking
public import AhlbergHoffman.Strict.R415.P1.Coding.Cuts
import Mathlib.Tactic

/-! # Meetings of tracked roads

At each crossing a canonical intersection occurrence is chosen. Since tracking is much
smaller than the spacing, the intersections with consecutive transverse roads occur in the
forward order.

A road `R` *tracks* the line `x + t a` within `r` (in the scaled frame norm) when, at every
occurrence `v`, `frame ((1/n) R(v) − (x + clock(v) a)) ` has norm at most `r`. Two tracked
roads with non-parallel directions meet at a common vertex (the
planar crossing lemma), and at every common vertex both clocks are within an explicit
distance of the oblique coordinates of the intersection of the two lines
(Cramer's rule). Consequently meetings with transverse roads whose
nominal positions are far apart occur in the forward order.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.R415.Recipes.Access

/-- The road `R` follows the line `x + t a` within `r` in the scaled frame norm, its clock
being the line parameter. -/
def Tracks (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n : ℝ) (R : ParametrizedWalk) (x a : Plane)
    (r : ℝ) : Prop :=
  ∀ v : ℝ, ‖frame ((1 / n) • walkPoint R v - (x + R.1.2 v • a))‖ ≤ r

/-- The integrator's tracking form, around a lattice displacement, is `Tracks`. -/
theorem tracks_of_displacement (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n : ℝ) (R : ParametrizedWalk)
    (d a : Plane) (r : ℝ)
    (h : ∀ u : ℝ, ‖frame ((1 / n) • (walkPoint R u - d) - R.1.2 u • a)‖ ≤ r) :
    Tracks frame n R ((1 / n) • d) a r := by
  intro v
  have hv := h v
  rwa [smul_sub, sub_sub] at hv

end AhlbergHoffman.Strict.R415.Recipes.Access
