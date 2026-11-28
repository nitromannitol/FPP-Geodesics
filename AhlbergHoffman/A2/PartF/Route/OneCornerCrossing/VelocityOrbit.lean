/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.FluxCell
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.VelocityMeasure

/-!
# Displacement sums and endpoint velocities

The crossing predecessor has displacement opposite to the outward step at its
new edge. The inverse crossing has displacement equal to the outward step at
its old edge. Covariance therefore identifies the two Birkhoff sums with cell positions.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

theorem zPos_one_eq_neg_outward (A : Config → Vertex → ℝ) (ξ : State) :
    toPlane (zPos A ξ 1) = -outwardStep (crossStep A ξ) := by
  simp only [zPos, crossAt_one, crossNext, predData, crossStep, moveBack, outwardStep,
    step_add_two, R418.toPlane_neg]
  rw [add_sub_cancel_left, neg_neg]

theorem zPos_neg_one_eq_outward (A : Config → Vertex → ℝ) (ξ : State) :
    toPlane (zPos A ξ (-1)) = outwardStep ξ := by
  simp only [zPos, crossAt_neg_one, crossPrev, succData, outwardStep, add_sub_cancel_left]

/-- Telescoping the covariant displacement along the two shifts. -/
theorem velocity_position_sums {A : Config → Vertex → ℝ} {ξ : State}
    (hS : ∀ j : ℕ, ∀ n : ℤ,
      zPos A ((crossStep A)^[j] ξ) n = zPos A ξ (n + j) - zPos A ξ j)
    (hR : ∀ j : ℕ, ∀ n : ℤ,
      zPos A ((crossBack A)^[j] ξ) n = zPos A ξ (n - j) - zPos A ξ (-(j : ℤ))) :
    (∀ n : ℕ, toPlane (zPos A ξ n) =
      -∑ k ∈ Finset.range n, outwardStep ((crossStep A)^[k + 1] ξ)) ∧
    (∀ n : ℕ, toPlane (zPos A ξ (-(n : ℤ))) =
      ∑ k ∈ Finset.range n, outwardStep ((crossBack A)^[k] ξ)) := by
  constructor
  · intro n
    induction n with
    | zero => simp [zPos_zero, toPlane]
    | succ n ih =>
      have he := congrArg toPlane (hS n 1)
      rw [zPos_one_eq_neg_outward, R418.toPlane_sub] at he
      rw [Nat.cast_succ, add_comm (n : ℤ) 1, Finset.sum_range_succ, neg_add, ← ih]
      rw [Function.iterate_succ_apply']
      exact (eq_sub_iff_add_eq.mp he).symm.trans (add_comm _ _)
  · intro n
    induction n with
    | zero => simp [zPos_zero, toPlane]
    | succ n ih =>
      have he := congrArg toPlane (hR n (-1))
      rw [zPos_neg_one_eq_outward, R418.toPlane_sub] at he
      rw [Nat.cast_succ, neg_add, Finset.sum_range_succ, ← ih]
      have hn : -(n : ℤ) + -1 = -1 - n := by omega
      rw [hn]
      exact (eq_sub_iff_add_eq.mp he).symm.trans (add_comm _ _)

/-- A cell position and either corner differ by a uniformly bounded vector. -/
theorem velocity_endpoint_of_position {A : Config → Vertex → ℝ} {ξ : State} {v : Plane}
    (hq : ξ.q = 0)
    (hf : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (zPos A ξ n)) atTop (𝓝 v))
    (hb : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (zPos A ξ (-(n : ℤ))))
      atTop (𝓝 (-v))) : HasVelocity A ξ v := by
  have hz (n : ℤ) : zPos A ξ n = (crossAt A ξ n).q := by
    simp only [zPos, hq, sub_zero]
  constructor <;> constructor
  · exact PartE.crossVel_tendsto_of_bounded hf fun n => by
      rw [hz]; exact PartE.crossVel_norm_toPlane_corner_sub_le _ _
  · exact PartE.crossVel_tendsto_of_bounded hb fun n => by
      rw [hz]; exact PartE.crossVel_norm_toPlane_corner_sub_le _ _
  · exact PartE.crossVel_tendsto_of_bounded hf fun n => by
      rw [hz]; exact PartE.crossVel_norm_toPlane_corner_sub_le _ _
  · exact PartE.crossVel_tendsto_of_bounded hb fun n => by
      rw [hz]; exact PartE.crossVel_norm_toPlane_corner_sub_le _ _

end OneCornerCrossingAux
end AhlbergHoffman.A2.PartF
