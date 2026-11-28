/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core

/-!
# Auxiliary facts for finite-geodesic stability
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem tendsto_walkCost_real {ω : Config} {ωs : ℕ → Config}
    (hconv : ∀ e, Tendsto (fun j => ωs j e) atTop (𝓝 (ω e)))
    {x y : ℤ × ℤ} (p : grid.Walk x y) :
    Tendsto (fun j => (walkCost (ωs j) p : ℝ)) atTop (𝓝 (walkCost ω p : ℝ)) := by
  have hωs : Tendsto ωs atTop (𝓝 ω) := tendsto_pi_nhds.2 hconv
  have hc : Continuous (fun ξ : Config => (walkCost ξ p : ℝ)) := by
    unfold walkCost
    fun_prop
  exact hc.continuousAt.tendsto.comp hωs

theorem eventually_forall_mem_finset {α : Type*} (s : Finset α) {P : α → ℕ → Prop}
    (hP : ∀ a ∈ s, ∀ᶠ j in atTop, P a j) :
    ∀ᶠ j in atTop, ∀ a ∈ s, P a j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall (by simp)
  | @insert a s ha ih =>
      have ih' : ∀ᶠ j in atTop, ∀ b ∈ s, P b j :=
        ih (fun b hb => hP b (Finset.mem_insert_of_mem hb))
      filter_upwards [ih', hP a (Finset.mem_insert_self a s)] with j hj ha'
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ha'
      · exact hj b hb

theorem grid_adj_neighbor_cases {u v : ℤ × ℤ} (h : grid.Adj u v) :
    v = u + (1, 0) ∨ v = u + (0, 1) ∨ v = u - (1, 0) ∨ v = u - (0, 1) := by
  change u ≠ v ∧
    ((v = u + (1, 0) ∨ v = u + (0, 1)) ∨ (u = v + (1, 0) ∨ u = v + (0, 1))) at h
  rcases h.2 with h | h
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases h with h | h
    · exact Or.inr (Or.inr (Or.inl (by rw [h]; simp)))
    · exact Or.inr (Or.inr (Or.inr (by rw [h]; simp)))

theorem grid_neighborSet_finite (u : ℤ × ℤ) : (grid.neighborSet u).Finite := by
  have hsub : grid.neighborSet u ⊆
      ({u + (1, 0), u + (0, 1), u - (1, 0), u - (0, 1)} : Set (ℤ × ℤ)) := by
    intro v hv
    change grid.Adj u v at hv
    rcases grid_adj_neighbor_cases hv with h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
  exact (by simp : ({u + (1, 0), u + (0, 1), u - (1, 0), u - (0, 1)} : Set (ℤ × ℤ)).Finite).subset hsub

end AhlbergHoffman.A2.PartC
