/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.PartB.TransferAux.Edge
public import AhlbergHoffman.Bigeo.Core.Paths
public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.Infra.RayGlue

/-!
# Helpers for the restore step of the one-block lemma

Helpers for `oneblock_witness_uses_lowered_edge`
(Part IV, Section 2.1).

* a line that avoids the edited edge stays a bigeodesic, keeps its segment costs and keeps every block
  test when the weight of the edge is raised back (`oneblockRestore_isBigeodesic_of_avoids`,
  `oneblockRestore_lineSegmentCost_update`, `oneblockRestore_blockTest_of_avoids`);
* the two arms of a bigeodesic are rays from the root and every step of the line is a step of one arm
  (`oneblockRestore_arm_mem_rays`, `oneblockRestore_exists_arm_index`, `oneblockRestore_arm_edge_eq`);
* two rays from a root with unique finite geodesics that use the same edge share the prefix through it
  (`oneblockRestore_prefix_eq`).
-/

public section

open scoped NNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- Lowering the weight of one edge lowers every weight pointwise. -/
theorem oneblockRestore_update_le {ω : Config} {e : Edge} {r : ℝ≥0} (hr : r ≤ ω e) (f : Edge) :
    Function.update ω e r f ≤ ω f := by
  by_cases hf : f = e
  · subst hf
    simpa only [Function.update_self] using hr
  · rw [Function.update_of_ne hf]

/-- Every edge of a ray segment is a step of the ray. -/
theorem oneblockRestore_exists_index_of_mem_edges_raySegment (g : ℕ → ℤ × ℤ)
    (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i : ℕ) :
    ∀ (n : ℕ) {f : Sym2 (ℤ × ℤ)}, f ∈ (raySegment g hg i n).edges →
      ∃ j : ℕ, f = s(g (i + j), g (i + (j + 1)))
  | 0, f, hf => by simp [raySegment] at hf
  | n + 1, f, hf => by
    rw [raySegment, SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append] at hf
    rcases hf with hf | hf
    · exact oneblockRestore_exists_index_of_mem_edges_raySegment g hg i n hf
    · exact ⟨n, by simpa using hf⟩

/-- A line that never uses the edge `e` and is a bigeodesic after the weight of `e` is lowered is a
bigeodesic before. -/
theorem oneblockRestore_isBigeodesic_of_avoids {ω : Config} {e : Edge} {r : ℝ≥0} (hr : r ≤ ω e)
    {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic (Function.update ω e r) q)
    (hno : ∀ j : ℤ, s(q j, q (j + 1)) ≠ (e : Sym2 (ℤ × ℤ))) : IsBigeodesic ω q := by
  intro i
  obtain ⟨hg, hseg⟩ := hbi i
  refine ⟨hg, fun a n => ?_⟩
  refine PartB.Transfer.isGeodesic_of_update_of_not_mem_edges hr (hseg a n) ?_
  intro hmem
  obtain ⟨j, hj⟩ := oneblockRestore_exists_index_of_mem_edges_raySegment _ hg a n hmem
  refine hno (i + ((a + j : ℕ) : ℤ)) ?_
  rw [hj]
  simp only [Nat.cast_add, Nat.cast_one, add_assoc]

/-- The cost of a segment of a line that avoids `e` does not depend on the weight of `e`. -/
theorem oneblockRestore_lineSegmentCost_update {ω : Config} {e : Edge} {r : ℝ≥0}
    {q : ℤ → ℤ × ℤ} (hq : ∀ k, grid.Adj (q k) (q (k + 1)))
    (hno : ∀ j : ℤ, s(q j, q (j + 1)) ≠ (e : Sym2 (ℤ × ℤ))) (i j : ℤ) :
    lineSegmentCost (Function.update ω e r) q hq i j = lineSegmentCost ω q hq i j := by
  unfold lineSegmentCost
  refine Finset.sum_congr rfl fun k _ => ?_
  have hne : (⟨s(q k, q (k + 1)), hq k⟩ : Edge) ≠ e := fun h => hno k (congrArg Subtype.val h)
  rw [Function.update_of_ne hne]

/-- A block test of the lowered configuration along a line that avoids `e` persists when the weight of
`e` is raised back: segment costs are unchanged and every walk costs at least as much. -/
theorem oneblockRestore_blockTest_of_avoids {ω : Config} {e : Edge} {r : ℝ≥0} (hr : r ≤ ω e)
    {q : ℤ → ℤ × ℤ} (hq : ∀ k, grid.Adj (q k) (q (k + 1)))
    (hno : ∀ j : ℤ, s(q j, q (j + 1)) ≠ (e : Sym2 (ℤ × ℤ))) {a b : ℤ} {M : ℝ}
    (h : BlockTest (Function.update ω e r) q hq a b M) : BlockTest ω q hq a b M := by
  intro i j hi hj P hP
  have h1 := h i j hi hj P hP
  rw [oneblockRestore_lineSegmentCost_update hq hno] at h1
  have h2 : (walkCost (Function.update ω e r) P : ℝ) ≤ walkCost ω P :=
    NNReal.coe_le_coe.2 (R418.Trap.walkCost_mono (oneblockRestore_update_le hr) P)
  linarith only [h1, h2]

/-- Both arms of a bigeodesic are geodesic rays from `q 0`. -/
theorem oneblockRestore_arm_mem_rays {ω : Config} {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic ω q)
    (pos : Bool) :
    (fun k : ℕ => if pos then q (k : ℤ) else q (-(k : ℤ))) ∈ rays ω (q 0) := by
  cases pos
  · exact Bigeo.lowerArm_mem_rays hbi
  · exact Bigeo.upperArm_mem_rays hbi

/-- Every step `{q j, q (j + 1)}` of a line is a step of one of its two arms. -/
theorem oneblockRestore_exists_arm_index (q : ℤ → ℤ × ℤ) (j : ℤ) :
    ∃ (pos' : Bool) (i' : ℕ),
      s((if pos' then q (i' : ℤ) else q (-(i' : ℤ))),
        (if pos' then q ((i' + 1 : ℕ) : ℤ) else q (-((i' + 1 : ℕ) : ℤ)))) = s(q j, q (j + 1)) := by
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    refine ⟨true, n, ?_⟩
    simp only [ite_true, Nat.cast_add, Nat.cast_one]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -((n + 1 : ℕ) : ℤ) := ⟨(-j - 1).toNat, by omega⟩
    refine ⟨false, n, ?_⟩
    have h : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
    simp only [Bool.false_eq_true, ite_false]
    rw [h, Sym2.eq_swap]

/-- The edge `e` at index `l` of the arm `pos` is the step `l` of the arm. -/
theorem oneblockRestore_arm_edge_eq (q : ℤ → ℤ × ℤ) (pos : Bool) (l : ℕ) {e : Sym2 (ℤ × ℤ)}
    (hel : e = if pos then s(q (l : ℤ), q ((l : ℤ) + 1)) else s(q (-(l : ℤ)), q (-(l : ℤ) - 1))) :
    s((if pos then q (l : ℤ) else q (-(l : ℤ))),
      (if pos then q ((l + 1 : ℕ) : ℤ) else q (-((l + 1 : ℕ) : ℤ)))) = e := by
  cases pos
  · have h : -((l + 1 : ℕ) : ℤ) = -(l : ℤ) - 1 := by push_cast; ring
    simp only [Bool.false_eq_true, ite_false] at hel ⊢
    rw [hel, h]
  · simp only [ite_true, Nat.cast_add, Nat.cast_one] at hel ⊢
    rw [hel]

/-- Two rays from a root, in a configuration with unique finite geodesics, whose steps `i` and `i'` use the
same edge, agree through the end of the step `i`. -/
theorem oneblockRestore_prefix_eq {ω : Config}
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {a : ℤ × ℤ} {g g' : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω a) (hg' : g' ∈ rays ω a) {i i' : ℕ}
    (h : s(g' i', g' (i' + 1)) = s(g i, g (i + 1))) : ∀ l ≤ i + 1, g' l = g l := by
  obtain ⟨hg'0, hadj', hgeo'⟩ := hg'
  subst hg'0
  have hp : IsGeodesic ω (Glue.rayPrefix g' hadj' (i' + 1)) :=
    Glue.isGeodesic_rayPrefix hadj' hgeo' _
  have hpv : ∀ l ≤ i' + 1, (Glue.rayPrefix g' hadj' (i' + 1)).getVert l = g' l :=
    fun l hl => R418.Trap.getVert_rayPrefix g' hadj' hl
  have hlen : (Glue.rayPrefix g' hadj' (i' + 1)).length = i' + 1 := Glue.length_rayPrefix _ _ _
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hii, hag⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hu hp hg (j := i' + 1) (m := i + 1)
      hlen.ge ((hpv _ le_rfl).trans h2)
    intro l hl
    rw [← hpv l (by omega)]
    exact hag l (by omega)
  · obtain ⟨hii, -⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hu hp hg (j := i') (m := i + 1)
      (by omega) ((hpv _ (by omega)).trans h1)
    obtain ⟨hii', -⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hu hp hg (j := i' + 1) (m := i)
      hlen.ge ((hpv _ le_rfl).trans h2)
    omega

end AhlbergHoffman.A2.EndBoundary
