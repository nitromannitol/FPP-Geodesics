/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Direction.Core

/-!
# The lattice form of the orbit separation premise

The planar premises of the direction reduction are replaced by one statement about lattice objects
only: the primal edges crossed by the orbit of a crossing state, and primal rays avoiding them.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

open AhlbergHoffman.A2.PartB

/-- The primal edge crossed by a crossing state: from its high corner to its low corner. -/
def crossedEdge {L : Config → ℝ} {B : Config → ℝ → Cocycle} (ξ : CrossingState L B) :
    Vertex × Vertex :=
  (Contour.corner ξ.q ξ.i, Contour.corner ξ.q (ξ.i + 1))

/-- The orbit of `ξ` under the successor and predecessor crosses the primal edge `e` (in either
order of its endpoints). -/
def OrbitCrosses (L : Config → ℝ) (B : Config → ℝ → Cocycle) (ξ : CrossingState L B)
    (e : Vertex × Vertex) : Prop :=
  ∃ k : ℕ, ∃ ζ : CrossingState L B,
    (ζ = (crossingSuccessor L B)^[k] ξ ∨ ζ = (crossingPredecessor L B)^[k] ξ) ∧
      (crossedEdge ζ = e ∨ crossedEdge ζ = e.swap)

/-- Lattice form of the planar premises: for a crossing state with nonzero velocity, two primal
rays escaping to infinity, started at the high and the low corner of its crossed edge, and
crossing no edge of its orbit, have their far directions in opposite closed semicircles of the
velocity direction. -/
def OrbitSeparation (L : Config → ℝ) (B : Config → ℝ → Cocycle) : Prop :=
  ∀ (ξ : CrossingState L B) (V : CrossingState L B → Plane),
    OrbitVelocity (crossingSuccessor L B) (crossingPredecessor L B) (crossingDisplacement L B) V ξ →
    V ξ ≠ 0 → ∀ gh gl : Ray,
      gh 0 = Contour.corner ξ.q ξ.i → gl 0 = Contour.corner ξ.q (ξ.i + 1) →
      (∀ n, grid.Adj (gh n) (gh (n + 1))) → (∀ n, grid.Adj (gl n) (gl (n + 1))) →
      Tendsto (fun n => ‖toPlane (gh n)‖) atTop atTop →
      Tendsto (fun n => ‖toPlane (gl n)‖) atTop atTop →
      (∀ n, ¬ OrbitCrosses L B ξ (gh n, gh (n + 1))) →
      (∀ n, ¬ OrbitCrosses L B ξ (gl n, gl (n + 1))) →
      (dir gh ⊆ upperArc ((‖V ξ‖)⁻¹ • V ξ) ∧ dir gl ⊆ lowerArc ((‖V ξ‖)⁻¹ • V ξ)) ∨
        (dir gh ⊆ lowerArc ((‖V ξ‖)⁻¹ • V ξ) ∧ dir gl ⊆ upperArc ((‖V ξ‖)⁻¹ • V ξ))

end AhlbergHoffman.A2.PartB.CornerFlux
