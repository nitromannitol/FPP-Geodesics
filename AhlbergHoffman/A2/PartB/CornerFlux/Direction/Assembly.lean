/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Direction.Core

/-!
# Small assembly lemmas for the direction reduction
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- A connected subset of a two-point set `{θ, -θ}` of a unit vector is a subsingleton. -/
theorem subsingleton_of_subset_pair {K : Set Plane} {θ : Plane} (hθ : ‖θ‖ = 1)
    (hK : IsPreconnected K) (hsub : K ⊆ {θ, -θ}) : K.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have hd : dist θ (-θ) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ θ, norm_smul, hθ]; norm_num
  have hcases : (x = θ ∧ y = -θ) ∨ (x = -θ ∧ y = θ) := by
    rcases hsub hx with rfl | rfl <;> rcases hsub hy with h | h <;> simp_all
  have hcover : K ⊆ Metric.ball θ 1 ∪ Metric.ball (-θ) 1 := by
    intro z hz
    rcases hsub hz with rfl | rfl
    · exact Or.inl (Metric.mem_ball_self one_pos)
    · exact Or.inr (Metric.mem_ball_self one_pos)
  have hθK : θ ∈ K ∧ -θ ∈ K := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy⟩
    · exact ⟨hy, hx⟩
  obtain ⟨z, hzK, hz1, hz2⟩ := hK _ _ Metric.isOpen_ball Metric.isOpen_ball hcover
    ⟨θ, hθK.1, Metric.mem_ball_self one_pos⟩ ⟨-θ, hθK.2, Metric.mem_ball_self one_pos⟩
  have := dist_triangle_left θ (-θ) z
  rw [Metric.mem_ball] at hz1 hz2
  rw [hd] at this
  linarith [dist_comm z (-θ)]

theorem inner_planeRot_smul_eq_zero {u θ : Plane} (h : u = θ ∨ u = -θ) (c : ℝ) :
    inner ℝ (planeRot u) (c • θ) = 0 := by
  rcases h with rfl | rfl <;> simp [inner_plane, planeRot] <;> ring

theorem inner_planeRot_eq_zero {u v : Plane} (hv : v ≠ 0)
    (h : u = (‖v‖)⁻¹ • v ∨ u = -((‖v‖)⁻¹ • v)) : inner ℝ (planeRot u) v = 0 := by
  have : v = ‖v‖ • ((‖v‖)⁻¹ • v) := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
  conv_lhs => rw [this]
  exact inner_planeRot_smul_eq_zero h _

end AhlbergHoffman.A2.PartB.CornerFlux
