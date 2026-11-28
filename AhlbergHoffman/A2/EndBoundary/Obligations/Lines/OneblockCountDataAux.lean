/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockDecrease
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockRestore
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Count
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Probability
public import AhlbergHoffman.A2.PartA.FiniteAncestryAux
public import AhlbergHoffman.R418.Sector.Bigeodesic
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.Rays

/-!
# Helpers for `exists_oneblock_resampling_data`

The tested arm of a line, the deterministic decrease-and-restore step at one lowered edge of the tested
arm, the index bound of that edge on the lowered line, and the charging bound for the two output arms.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- The arm of the line `q` indexed by `ℕ`: `j ↦ q j` for `pos = true`, `j ↦ q (-j)` otherwise. -/
def oneblockCountDataArm (pos : Bool) (q : ℤ → ℤ × ℤ) (j : ℕ) : ℤ × ℤ :=
  if pos then q (j : ℤ) else q (-(j : ℤ))

/-- The level event of a prescription, as in the statement of `exists_oneblock_resampling_data`. -/
def oneblockCountDataLevel (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ))) (Bs : List (ℤ × ℤ × ℕ))
    (pos : Bool) (k : ℕ) (M : ℝ) : Set Config :=
  {ω | ∃ m : ℕ, k ≤ m ∧ ∃ q : ℤ → ℤ × ℤ,
    ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
    q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
      (∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
      BlockTest ω q hq (if pos then (k : ℤ) else -(m : ℤ)) (if pos then (m : ℤ) else -(k : ℤ)) M}

/-- The conclusion of the Borel selection of a witness at a configuration. -/
def oneblockCountDataWitness (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ))) (Bs : List (ℤ × ℤ × ℕ))
    (pos : Bool) (k : ℕ) (M : ℝ) (m : Config → ℕ) (q : Config → ℤ → ℤ × ℤ) (ω : Config) : Prop :=
  k ≤ m ω ∧ ∃ hq : (∀ j : ℤ, grid.Adj (q ω j) (q ω (j + 1))),
    q ω 0 = o ∧ Function.Injective (q ω) ∧ IsBigeodesic ω (q ω) ∧ (∀ c ∈ S, q ω c.1 = c.2) ∧
    (∀ b ∈ Bs, BlockTest ω (q ω) hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
    BlockTest ω (q ω) hq (if pos then (k : ℤ) else -(m ω : ℤ)) (if pos then (m ω : ℤ) else -(k : ℤ)) M

theorem oneblockCountData_arm_true (q : ℤ → ℤ × ℤ) :
    oneblockCountDataArm true q = fun j : ℕ => q (j : ℤ) := rfl

theorem oneblockCountData_arm_false (q : ℤ → ℤ × ℤ) :
    oneblockCountDataArm false q = fun j : ℕ => q (-(j : ℤ)) := rfl

theorem oneblockCountData_arm_mem_rays {ω : Config} {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic ω q)
    {o : ℤ × ℤ} (hq0 : q 0 = o) (pos : Bool) :
    oneblockCountDataArm pos q ∈ rays ω o := by
  cases pos
  · rw [oneblockCountData_arm_false]
    refine ⟨by simpa only [Nat.cast_zero, neg_zero] using hq0, ?_⟩
    have h := R418.Sector.isBigeodesic_neg hbi 0
    simpa only [zero_add] using h
  · rw [oneblockCountData_arm_true]
    refine ⟨by simpa only [Nat.cast_zero] using hq0, ?_⟩
    have h := hbi 0
    simpa only [zero_add] using h

theorem oneblockCountData_edge_eq {q : ℤ → ℤ × ℤ} {e : Edge} (pos : Bool) (l : ℕ)
    (h : s(oneblockCountDataArm pos q l, oneblockCountDataArm pos q (l + 1)) =
      (e : Sym2 (ℤ × ℤ))) :
    (e : Sym2 (ℤ × ℤ)) =
      if pos then s(q (l : ℤ), q ((l : ℤ) + 1)) else s(q (-(l : ℤ)), q (-(l : ℤ) - 1)) := by
  cases pos
  · simp only [oneblockCountDataArm, Bool.false_eq_true, ite_false, Nat.cast_add, Nat.cast_one,
      neg_add'] at h ⊢
    exact h.symm
  · simp only [oneblockCountDataArm, ite_true, Nat.cast_add, Nat.cast_one] at h ⊢
    exact h.symm

theorem oneblockCountData_blockTest_mono {ω : Config} {q : ℤ → ℤ × ℤ}
    {hq : ∀ k, grid.Adj (q k) (q (k + 1))} {a b : ℤ} {M M' : ℝ} (h : BlockTest ω q hq a b M)
    (hMM : M' ≤ M) : BlockTest ω q hq a b M' := by
  intro i j hi hj P hP
  have := h i j hi hj P hP
  linarith only [this, hMM]

/-- **Decrease and restore at one edge.** Lowering an edge of the tested arm of the input witness at
index `i ≥ k` below `ω e - δ` keeps the input line a bigeodesic, puts the lowered configuration in the
next level, and forces every output witness there to use the same edge at the same index on one of
its arms. -/
theorem oneblockCountData_point (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ))) (Bs : List (ℤ × ℤ × ℕ))
    (hBsab : ∀ b ∈ Bs, b.1 ≤ b.2.1) (pos : Bool) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (h : ℕ)
    (m : Config → ℕ) (q : Config → ℤ → ℤ × ℤ)
    (hqw : ∀ ω ∈ oneblockCountDataLevel o S Bs pos k ((h : ℝ) * δ),
      oneblockCountDataWitness o S Bs pos k ((h : ℝ) * δ) m q ω)
    (m' : Config → ℕ) (q' : Config → ℤ → ℤ × ℤ)
    (hq'w : ∀ ω ∈ oneblockCountDataLevel o S Bs pos k (((h + 1 : ℕ) : ℝ) * δ),
      oneblockCountDataWitness o S Bs pos k (((h + 1 : ℕ) : ℝ) * δ) m' q' ω)
    (ω : Config) (hωJ : ω ∈ oneblockCountDataLevel o S Bs pos k ((h : ℝ) * δ))
    (hωnot : ω ∉ oneblockCountDataLevel o S Bs pos k (((h + 1 : ℕ) : ℝ) * δ))
    (e : Edge) (r : ℝ≥0) (hr : (r : ℝ) + δ < (ω e : ℝ))
    (hω' : IsMetricConfig (Function.update ω e r)) (i : ℕ) (hki : k ≤ i)
    (hei : s(oneblockCountDataArm pos (q ω) i, oneblockCountDataArm pos (q ω) (i + 1)) =
      (e : Sym2 (ℤ × ℤ))) :
    IsBigeodesic (Function.update ω e r) (q ω) ∧
      Function.update ω e r ∈ oneblockCountDataLevel o S Bs pos k (((h + 1 : ℕ) : ℝ) * δ) ∧
      ∃ b : Bool, s(oneblockCountDataArm b (q' (Function.update ω e r)) i,
        oneblockCountDataArm b (q' (Function.update ω e r)) (i + 1)) = (e : Sym2 (ℤ × ℤ)) := by
  obtain ⟨hkm, hq, hq0, hinj, hbi, hS, hBs, hM⟩ := hqw ω hωJ
  have hrle : r ≤ ω e := NNReal.coe_le_coe.1 (by linarith only [hr, hδ])
  have hel := oneblockCountData_edge_eq pos i hei
  obtain ⟨hbi', hBs', hM'⟩ := oneblock_update_of_lowered_edge ω (q ω) hq hinj hbi Bs hBsab hBs pos k
    (m ω) _ hM e r hrle i hki hel
  have hmem : Function.update ω e r ∈
      oneblockCountDataLevel o S Bs pos k (((h + 1 : ℕ) : ℝ) * δ) := by
    refine ⟨max (m ω) (i + 1), le_max_of_le_right (by omega), q ω, hq, hq0, hinj, hbi', hS, hBs',
      oneblockCountData_blockTest_mono hM' ?_⟩
    push_cast
    linarith only [hr, hδ]
  obtain ⟨hkm', hq', hq'0, hinj', hbi'', hS', hBs'', hM''⟩ := hq'w _ hmem
  obtain ⟨pos', hpos'⟩ := oneblock_witness_uses_lowered_edge ω o S Bs pos k
    (((h + 1 : ℕ) : ℝ) * δ) (oneblockCountDataLevel o S Bs pos k (((h + 1 : ℕ) : ℝ) * δ)) rfl
    hωnot e r hrle hω' (q ω) hq0 hbi' i hel (m' (Function.update ω e r)) hkm'
    (q' (Function.update ω e r)) hq' hq'0 hinj' hbi'' hS' hBs'' hM''
  refine ⟨hbi', hmem, pos', ?_⟩
  have h1 := hpos' i (by omega)
  have h2 := hpos' (i + 1) le_rfl
  have h1' : oneblockCountDataArm pos' (q' (Function.update ω e r)) i =
      oneblockCountDataArm pos (q ω) i := h1
  have h2' : oneblockCountDataArm pos' (q' (Function.update ω e r)) (i + 1) =
      oneblockCountDataArm pos (q ω) (i + 1) := by
    simpa only [oneblockCountDataArm, Nat.cast_add, Nat.cast_one] using h2
  rw [h1', h2']
  exact hei

/-- The index of a lowered edge of a selected arm inside the box is bounded by the length event. -/
theorem oneblockCountData_index_le {ω : Config} {e : Edge} {r : ℝ≥0} (hr : r ≤ ω e)
    (hω' : IsMetricConfig (Function.update ω e r)) {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ n → max |y.1| |y.2| ≤ n →
      ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * n)
    (hebox : PartB.IsBoxEdge n e) {o : ℤ × ℤ} (ho : max |o.1| |o.2| ≤ n) (pos : Bool)
    {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic (Function.update ω e r) q) (hq0 : q 0 = o) {i : ℕ}
    (hei : s(oneblockCountDataArm pos q i, oneblockCountDataArm pos q (i + 1)) =
      (e : Sym2 (ℤ × ℤ))) :
    ((i + 1 : ℕ) : ℝ) ≤ 2 * L * n + 1 :=
  PartB.Transfer.edge_index_le_of_update hr hω' hbound hebox ho
    (oneblockCountData_arm_mem_rays hbi hq0 pos) hei hL

/-- Two output arms of `K` edges each account for at most `2 K` distinct edges. -/
theorem oneblockCountData_card_le (a : Bool → Config → ℕ → ℤ × ℤ) (K : ℕ) (ω : Config)
    (F : Finset Edge) (hF : ∀ e ∈ F, ∃ b, ω ∈ PartB.Transfer.prefixEdgeEvent (a b) K e) :
    F.card ≤ 2 * K := by
  classical
  have hsub : F ⊆ F.filter (fun e => ω ∈ PartB.Transfer.prefixEdgeEvent (a true) K e) ∪
      F.filter (fun e => ω ∈ PartB.Transfer.prefixEdgeEvent (a false) K e) := by
    intro e he
    obtain ⟨b, hb⟩ := hF e he
    cases b
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, hb⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, hb⟩)
  calc F.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ K + K := add_le_add
        (PartB.Transfer.card_le_of_prefixEdgeEvent (a true) K ω _ fun e he =>
          (Finset.mem_filter.1 he).2)
        (PartB.Transfer.card_le_of_prefixEdgeEvent (a false) K ω _ fun e he =>
          (Finset.mem_filter.1 he).2)
    _ = 2 * K := by ring

end AhlbergHoffman.A2.EndBoundary
