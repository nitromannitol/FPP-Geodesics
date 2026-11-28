/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockDecreaseAux

/-!
# Helpers: block tests after lowering an edge of the line

Part IV, Section 2.1 (the decrease step of `lem:oneblock`). The line `q` is an
injective bigeodesic of `ω`, the weight of the edge `e = {q_c, q_{c+1}}` is lowered to `r ≤ ω e`, and
`d = ω e - r` is the saving.

* `oneblockDec_blockTest_persist`: an old block test on `q[a, b]`, `a ≤ b`, persists. Every pair `(i, j)` is
  extended along the two tails of `q` to a pair whose segment contains `e`; a walk avoiding the interval
  is extended by the tails (which avoid it by injectivity), its loop erasure uses `e` at most once, so
  it saves at most `d`, while the segment saves exactly `d`;
* `oneblockDec_blockTest_new`: a block test on an interval whose index range contains both endpoints of
  `e` improves by `d`, because an avoiding walk misses `e`.
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- An old block test persists after lowering an edge of the line (well-formed bounds `a ≤ b`). -/
theorem oneblockDec_blockTest_persist (ω : Config) (q : ℤ → ℤ × ℤ)
    (hq : ∀ j : ℤ, grid.Adj (q j) (q (j + 1))) (hinj : Function.Injective q) (hbi : IsBigeodesic ω q)
    (e : Edge) (r : ℝ≥0) (hr : r ≤ ω e) (c : ℤ)
    (hec : (e : Sym2 (ℤ × ℤ)) = s(q c, q (c + 1))) (a b : ℤ) (hab : a ≤ b) (M : ℝ)
    (hT : BlockTest ω q hq a b M) :
    BlockTest (Function.update ω e r) q hq a b M := by
  intro i j hi hj P hP
  have hi'i : min i c ≤ i := min_le_left _ _
  have hjj' : j ≤ max j (c + 1) := le_max_left _ _
  have hi'c : min i c ≤ c := min_le_right _ _
  have hcj' : c + 1 ≤ max j (c + 1) := le_max_right _ _
  have hij : i ≤ j := by omega
  let Tl := PartC.RowVelocity.segment hbi (min i c) i hi'i
  let Tr := PartC.RowVelocity.segment hbi j (max j (c + 1)) hjj'
  let P' : grid.Walk (q (min i c)) (q (max j (c + 1))) := (Tl.append P).append Tr
  have hP' : ∀ v ∈ P'.support, v ∉ q '' Set.Icc a b := by
    intro v hv hvim
    obtain ⟨t, ht, rfl⟩ := hvim
    rw [Set.mem_Icc] at ht
    simp only [P', SimpleGraph.Walk.mem_support_append_iff] at hv
    rcases hv with (hv | hv) | hv
    · obtain ⟨t', h1, h2, h3⟩ := oneblockDec_segment_support hbi _ _ hi'i hv
      have := hinj h3
      omega
    · exact hP _ hv ⟨t, Set.mem_Icc.2 ht, rfl⟩
    · obtain ⟨t', h1, h2, h3⟩ := oneblockDec_segment_support hbi _ _ hjj' hv
      have := hinj h3
      omega
  have h1 := hT (min i c) (max j (c + 1)) (by omega) (by omega) P'.bypass
    (fun v hv => hP' v (SimpleGraph.Walk.support_bypass_subset_support _ hv))
  have h2 := PartB.Transfer.walkCost_le_update_add hr P'.bypass_isPath
  have h3 := PartB.Transfer.walkCost_bypass_le (Function.update ω e r) P'
  have h3' : (walkCost (Function.update ω e r) P'.bypass : ℝ) ≤
      walkCost (Function.update ω e r) P' := by exact_mod_cast h3
  have h4 : (walkCost (Function.update ω e r) P' : ℝ) =
      (walkCost (Function.update ω e r) Tl : ℝ) + walkCost (Function.update ω e r) P +
        walkCost (Function.update ω e r) Tr := by
    simp only [P', Glue.walkCost_append, NNReal.coe_add]
  have h5 := oneblockDec_walkCost_segment (Function.update ω e r) hbi hq (min i c) i hi'i
  have h6 := oneblockDec_walkCost_segment (Function.update ω e r) hbi hq j (max j (c + 1)) hjj'
  have h7 := oneblockDec_lineSegmentCost_update ω hq hinj r hec (i := min i c)
    (j := max j (c + 1)) hi'c (by omega)
  have h9 := oneblockDec_lineSegmentCost_add (Function.update ω e r) q hq
    (i := min i c) (k := j) (j := max j (c + 1)) (by omega) hjj'
  have h10 := oneblockDec_lineSegmentCost_add (Function.update ω e r) q hq
    (i := min i c) (k := i) (j := j) hi'i hij
  linarith only [h1, h2, h3', h4, h5, h6, h7, h9, h10]

/-- A block test on an interval whose index range contains both endpoints of the lowered edge `e`
improves by the saving. -/
theorem oneblockDec_blockTest_new (ω : Config) (q : ℤ → ℤ × ℤ)
    (hq : ∀ j : ℤ, grid.Adj (q j) (q (j + 1))) (hinj : Function.Injective q)
    (e : Edge) (r : ℝ≥0) (c : ℤ) (hec : (e : Sym2 (ℤ × ℤ)) = s(q c, q (c + 1)))
    (a₀ b₀ a₁ b₁ : ℤ) (ha : a₁ ≤ a₀) (hb : b₀ ≤ b₁) (hca : a₁ ≤ c) (hcb : c + 1 ≤ b₁) (M : ℝ)
    (hT : BlockTest ω q hq a₀ b₀ M) :
    BlockTest (Function.update ω e r) q hq a₁ b₁ (M + ((ω e : ℝ) - r)) := by
  intro i j hi hj P hP
  have hP1 : (e : Sym2 (ℤ × ℤ)) ∉ P.edges := by
    intro hmem
    rw [hec] at hmem
    exact hP _ (SimpleGraph.Walk.fst_mem_support_of_mem_edges P hmem)
      ⟨c, Set.mem_Icc.2 ⟨hca, by omega⟩, rfl⟩
  have hcost : walkCost (Function.update ω e r) P = walkCost ω P :=
    PartB.Transfer.walkCost_update_eq_of_not_mem_edges P hP1
  have hseg := oneblockDec_lineSegmentCost_update ω hq hinj r hec (i := i) (j := j)
    (by omega) (by omega)
  have h := hT i j (by omega) (by omega) P
    (fun v hv hvim => hP v hv (Set.image_mono (Set.Icc_subset_Icc ha hb) hvim))
  rw [hseg, hcost]
  linarith only [h]

end AhlbergHoffman.A2.EndBoundary
