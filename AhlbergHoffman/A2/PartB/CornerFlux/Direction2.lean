/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Direction2.Core

/-!
# The current forces a singleton direction set, from the lattice separation premise

A crossing state with nonzero velocity confines the common direction set to the two unit vectors
along its velocity, from the lattice statement `OrbitSeparation`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

open AhlbergHoffman.A2.PartB

theorem subset_pm_of_lattice {L : Config → ℝ} {B : Config → ℝ → Cocycle}
    (hSep : OrbitSeparation L B)
    {Ga Gb : Config → Vertex → Ray} {τ : Config → ℕ → ℝ} {K : Set Plane}
    (ξ : CrossingState L B) (V : CrossingState L B → Plane)
    (hV : OrbitVelocity (crossingSuccessor L B) (crossingPredecessor L B)
      (crossingDisplacement L B) V ξ)
    (hne : V ξ ≠ 0) (hpos : ∀ e : Edge, 0 < ξ.ω e)
    (hcommon : ∀ x g, Interior Ga Gb ξ.ω x g → dir g = K)
    (hphase : PhaseAt B τ Ga Gb ξ.ω ξ.t ξ.s) :
    K ⊆ {(‖V ξ‖)⁻¹ • V ξ, -((‖V ξ‖)⁻¹ • V ξ)} := by
  have hout := ξ.outgoing
  have hph := hphase ξ.regular
  obtain ⟨gh, hgh, -, hgpos⟩ := (hph (Contour.corner ξ.q ξ.i)).1 hout.1
  obtain ⟨gl, hgl, -, hglneg⟩ := (hph (Contour.corner ξ.q (ξ.i + 1))).2 hout.2
  have hadjh : ∀ n, grid.Adj (gh n) (gh (n + 1)) := hgh.1.2.1
  have hadjl : ∀ n, grid.Adj (gl n) (gl (n + 1)) := hgl.1.2.1
  have hescape : ∀ g : Ray, g ∈ rays ξ.ω (g 0) →
      Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop := fun g hg =>
    R418.tendsto_norm_toPlane_cofinite.comp (R418.Trap.tendsto_cofinite_of_mem_rays hpos hg)
  have hKh := hcommon _ _ hgh
  have hKl := hcommon _ _ hgl
  have hθ := norm_unit_smul hne
  have hsplit := hSep ξ V hV hne gh gl hgh.1.1 hgl.1.1 hadjh hadjl
    (hescape gh (by rw [hgh.1.1]; exact hgh.1)) (hescape gl (by rw [hgl.1.1]; exact hgl.1))
    (fun n => not_orbitCrosses_of_above ξ (hgpos n) (hgpos (n + 1)))
    (fun n => not_orbitCrosses_of_below ξ (hglneg n) (hglneg (n + 1)))
  intro u hu
  have hu1 : u ∈ dir gh := hKh ▸ hu
  have hu2 : u ∈ dir gl := hKl ▸ hu
  rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases eq_or_eq_neg_of_mem_arcs hθ (h1 hu1) (h2 hu2) with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rcases eq_or_eq_neg_of_mem_arcs hθ (h2 hu2) (h1 hu1) with h | h
    · exact Or.inl h
    · exact Or.inr h

end AhlbergHoffman.A2.PartB.CornerFlux
