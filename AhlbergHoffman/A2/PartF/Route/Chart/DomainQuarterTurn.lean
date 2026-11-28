/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Chart.DomainCone
public import AhlbergHoffman.A2.PartF.Route.Chart.DomainEvent
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem

/-!
# Choosing the quarter turn of the narrow chart

One of four quarter turns places the centre
in the upper diagonal sector. Rotation preserves the net, support, narrow
width and the outer measure of the realized slope event; the angular
estimate then proves (C1).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

namespace ChartAux

theorem exists_upper_sector_turn (c : Plane) :
    ∃ n : ℕ, n ≤ 3 ∧ |((rotInvL : Plane → Plane)^[n] c) 0| ≤
      ((rotInvL : Plane → Plane)^[n] c) 1 := by
  rcases le_total |c 0| |c 1| with h | h
  · by_cases hy : 0 ≤ c 1
    · exact ⟨0, by omega, by simpa only [Function.iterate_zero, id_eq, abs_of_nonneg hy] using h⟩
    · refine ⟨2, by omega, ?_⟩
      simpa [Function.iterate_succ_apply', rotInvL_apply, abs_of_nonpos (le_of_not_ge hy)] using h
  · by_cases hx : 0 ≤ c 0
    · refine ⟨3, by omega, ?_⟩
      simpa [Function.iterate_succ_apply', rotInvL_apply, abs_of_nonneg hx] using h
    · refine ⟨1, by omega, ?_⟩
      simpa [rotInvL_apply, abs_of_nonpos (le_of_not_ge hx)] using h

theorem net_rotateSlope {D Q : Set Slope} (hQ : IsSlopeNet D Q)
    {ρ : Slope} (hρ : ρ ∈ Q) : rotateSlope ρ ∈ Q := by
  obtain ⟨σ, hσ, he⟩ := (hQ.2.2.2.2 ρ hρ).1
  have heq : σ = rotateSlope ρ := ContinuousLinearMap.ext he
  exact heq ▸ hσ

end ChartAux

open ChartAux

theorem Route.F207 : Stmt.F207 := by
  intro P _ hP μ hμ Q hQ J hl hr hne hsl hsr hnarrow
  obtain ⟨c, hc, w, hw, hnarrow⟩ := hnarrow
  have hrot (x : Plane) : μ.1 (planeRot x) = μ.1 x :=
    (isShapeNorm_symmetric P hP.symmetric hμ x).1
  have hdata (n : ℕ) :
      let K := rotateChart^[n] J
      let d := (rotInvL : Plane → Plane)^[n] c
      K.ρl ∈ Q ∧ K.ρr ∈ Q ∧ K.ρl ≠ K.ρr ∧
        IsSupporting μ K.ρl ∧ IsSupporting μ K.ρr ∧ ‖d‖ = 1 ∧
        (∀ ρ ∈ K.arc μ, ∀ u ∈ contactArc μ ρ, InnerProductGeometry.angle u d < w / 2) ∧
        P {ω : Config | ∃ x : PartB.CornerFlux.Vertex,
          ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ K.int μ} =
        P {ω : Config | ∃ x : PartB.CornerFlux.Vertex,
          ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ} := by
    induction n with
    | zero => exact ⟨hl, hr, hne, hsl, hsr, hc, hnarrow, rfl⟩
    | succ n ih =>
      obtain ⟨hln, hrn, hnen, hsln, hsrn, hcn, hnarrown, hmeasn⟩ := ih
      simp only [Function.iterate_succ_apply']
      refine ⟨net_rotateSlope hQ hln, net_rotateSlope hQ hrn,
        fun he => hnen (rotateSlope_injective he),
        (supporting_rotateSlope_iff hrot _).mpr hsln,
        (supporting_rotateSlope_iff hrot _).mpr hsrn, ?_,
        narrow_rotateChart hrot hnarrown,
        (measure_rotate_event hP.symmetric.1 hrot _).trans hmeasn⟩
      rw [norm_rotInvL, hcn]
  obtain ⟨n, -, hsector⟩ := exists_upper_sector_turn c
  obtain ⟨hln, hrn, hnen, hsln, hsrn, hcn, hnarrown, hmeasn⟩ := hdata n
  refine ⟨rotateChart^[n] J, ⟨hln, hrn, hnen, hsln, hsrn, ?_⟩, hmeasn⟩
  refine ⟨(rotInvL : Plane → Plane)^[n] c, hcn, w, hw, hnarrown, ?_⟩
  intro d hd hangle
  apply angle_mem_upper_cone hcn hd hsector
  linarith only [hangle, hw]

end AhlbergHoffman.A2.PartF
