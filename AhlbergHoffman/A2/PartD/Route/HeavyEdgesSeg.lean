/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.Infra.RayGlue

/-!
# Ray segments: cost, heavy-edge count and edge indices (deterministic part)

For a path `g : ℕ → ℤ²` with adjacent consecutive points, the walk `raySegment g hg i d` has cost the sum
of the weights of the edges `s(g (i + k), g (i + k + 1))`, `k < d`, and its number of heavy darts is the
number of indices `k < d` with a heavy edge.
-/

@[expose] public section

open Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman AhlbergHoffman.A2

/-- The `k`-th edge of the path `g` (from index `k` to `k + 1`). -/
def heavyRayEdge (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (k : ℕ) : Edge :=
  ⟨s(g k, g (k + 1)), hg k⟩

theorem heavySeg_walkCost (ω : Config) (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (i d : ℕ) :
    walkCost ω (raySegment g hg i d) = ∑ k ∈ Finset.range d, ω (heavyRayEdge g hg (i + k)) := by
  induction d with
  | zero => simp [raySegment, walkCost]
  | succ d ih =>
    rw [raySegment, SimpleGraph.Walk.concat_eq_append, Glue.walkCost_append, ih, Finset.sum_range_succ]
    simp [walkCost, heavyRayEdge]
    rfl

theorem heavySeg_countP (ω : Config) (t : ℝ) (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (i d : ℕ) :
    (raySegment g hg i d).darts.countP (fun dt => t < (ω ⟨dt.edge, dt.edge_mem⟩ : ℝ)) =
      ((Finset.range d).filter fun k => t < (ω (heavyRayEdge g hg (i + k)) : ℝ)).card := by
  induction d with
  | zero => simp [raySegment]
  | succ d ih =>
    rw [raySegment, SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.countP_append, ih,
      Finset.range_add_one, Finset.filter_insert]
    have h1 : List.countP (fun dt => decide (t < (ω ⟨dt.edge, dt.edge_mem⟩ : ℝ)))
        [SimpleGraph.Dart.mk (g (i + d), g (i + (d + 1))) (hg (i + d))] =
        if t < (ω (heavyRayEdge g hg (i + d)) : ℝ) then 1 else 0 := by
      simp only [List.countP_cons, List.countP_nil, zero_add, decide_eq_true_eq]
      rfl
    by_cases ht : t < (ω (heavyRayEdge g hg (i + d)) : ℝ)
    · rw [ite_eq_left ht, Finset.card_insert_of_notMem (by simp)]
      rw [h1, ite_eq_left ht]
    · rw [ite_eq_right_iff.2 (fun h => absurd h ht), h1, ite_eq_right_iff.2 (fun h => absurd h ht)]
      rfl

/-- Distinct indices of an injective path give distinct edges. -/
theorem heavyRayEdge_injective {g : ℕ → ℤ × ℤ} (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (hinj : Function.Injective g) : Function.Injective (heavyRayEdge g hg) := by
  intro i j hij
  have h : s(g i, g (i + 1)) = s(g j, g (j + 1)) := congrArg Subtype.val hij
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hinj h1
  · have := hinj h1
    have := hinj h2
    omega

end AhlbergHoffman.A2.PartD
