/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Trap.Walk

/-!
# Orientation and agreement of finite geodesic prefixes
-/

public section

namespace AhlbergHoffman.Ordinary.ExistsPrefixOfForallIsGeodesicMemEdgesAux

/-- Along a geodesic, the distance from its root increases strictly at each edge. -/
theorem distance_step {ω : Config} (hpos : ∀ e : Edge, 0 < ω e)
    {x z : ℤ × ℤ} {p : grid.Walk x z} (hp : IsGeodesic ω p)
    {m : ℕ} (hm : m < p.length) :
    (passageTime ω x (p.getVert m) : ℝ) < passageTime ω x (p.getVert (m + 1)) := by
  have h₀ := R418.Trap.passageTime_getVert hp (Nat.le_of_lt hm)
  have h₁ := R418.Trap.passageTime_getVert hp (Nat.succ_le_of_lt hm)
  have hadj := p.adj_getVert_succ hm
  have hw : 0 < R418.Exist.wt ω (p.getVert m) (p.getVert (m + 1)) := by
    simpa only [R418.Exist.wt, dite_eq_left hadj, NNReal.coe_pos] using
      hpos ⟨s(p.getVert m, p.getVert (m + 1)), hadj⟩
  rw [Finset.sum_range_succ] at h₁
  rw [h₀, h₁]
  exact lt_add_of_pos_right _ hw

/-- Uniqueness identifies two geodesic prefixes ending at the same vertex. -/
theorem prefixes_agree {ω : Config}
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {x z w : ℤ × ℤ} {p : grid.Walk x z} {q : grid.Walk x w}
    (hp : IsGeodesic ω p) (hq : IsGeodesic ω q)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ q.length)
    (he : p.getVert i = q.getVert j) :
    i = j ∧ ∀ k ≤ j, p.getVert k = q.getVert k := by
  let r := (p.take i).copy rfl he
  have hr : IsGeodesic ω r := by
    have ht := R418.Trap.isGeodesic_take hp i
    unfold IsGeodesic at ht ⊢
    rw [Glue.walkCost_copy, ht, he]
  have heq : r = q.take j := (hu _ _).unique hr (R418.Trap.isGeodesic_take hq j)
  have hl := congrArg SimpleGraph.Walk.length heq
  simp only [r, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
    min_eq_left hi, min_eq_left hj] at hl
  refine ⟨hl, fun k hk => ?_⟩
  have hv := congrArg (fun s => SimpleGraph.Walk.getVert s k) heq
  simpa only [r, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
    min_eq_right (hl.symm ▸ hk), min_eq_right hk] using hv

end AhlbergHoffman.Ordinary.ExistsPrefixOfForallIsGeodesicMemEdgesAux
