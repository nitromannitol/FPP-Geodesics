/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.IndexedParameter

/-! # Cumulative variation depends only on the order type

Two enumerated tables related by an order-compatible total correspondence have the same
cumulative variation up to corresponding nodes. -/

@[expose] public section

open Set
open scoped ENNReal Classical

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- One inequality of the invariance of the indexed variation under an order-compatible
correspondence of two enumerations. -/
theorem indexedVariation_le_of_match {q q' v v' : ℕ → ℝ} {M : ℕ → ℕ → Prop}
    (hM : ∀ n', ∃ n, M n' n)
    (hlt : ∀ i' i j' j, M i' i → M j' j → (q' i' < q' j' ↔ q i < q j))
    (hv : ∀ n' n, M n' n → v' n' = v n) (hq0 : ∀ i, 0 ≤ q i)
    {n' n : ℕ} (hnn : M n' n) :
    indexedVariation q' v' 0 (q' n') ≤ indexedVariation q v 0 (q n) := by
  choose f hf using hM
  unfold indexedVariation
  apply iSup_le
  rintro ⟨k, u'⟩
  split_ifs with h
  · have hmono : Monotone (fun i => q (f (u' i))) := by
      intro i j hij
      by_contra hcon
      have hlt' : q (f (u' j)) < q (f (u' i)) := not_le.mp hcon
      have := (hlt _ _ _ _ (hf (u' j)) (hf (u' i))).mpr hlt'
      exact absurd (h.1 hij) (not_le.mpr this)
    have hmem : ∀ i, q (f (u' i)) ∈ Icc (0 : ℝ) (q n) := by
      intro i
      refine ⟨hq0 _, ?_⟩
      by_contra hcon
      have hlt' : q n < q (f (u' i)) := not_le.mp hcon
      have := (hlt _ _ _ _ hnn (hf (u' i))).mpr hlt'
      exact absurd (h.2 i).2 (not_le.mpr this)
    refine le_trans (le_of_eq ?_) (le_iSup (fun p : (n : ℕ) × (Fin (n + 1) → ℕ) =>
      if Monotone (fun i => q (p.2 i)) ∧ ∀ i, q (p.2 i) ∈ Icc (0 : ℝ) (q n) then
        ∑ i : Fin p.1, edist (v (p.2 i.succ)) (v (p.2 i.castSucc)) else 0)
      ⟨k, fun i => f (u' i)⟩)
    rw [ite_eq_left ⟨hmono, hmem⟩]
    apply Finset.sum_congr rfl
    intro i _
    rw [hv _ _ (hf (u' i.succ)), hv _ _ (hf (u' i.castSucc))]
  · exact bot_le

/-- The indexed variation up to corresponding nodes is invariant under an order-compatible
total correspondence. -/
theorem indexedVariation_eq_of_match {q q' v v' : ℕ → ℝ} {M : ℕ → ℕ → Prop}
    (hM1 : ∀ n', ∃ n, M n' n) (hM2 : ∀ n, ∃ n', M n' n)
    (hlt : ∀ i' i j' j, M i' i → M j' j → (q' i' < q' j' ↔ q i < q j))
    (hv : ∀ n' n, M n' n → v' n' = v n) (hq0 : ∀ i, 0 ≤ q i) (hq0' : ∀ i, 0 ≤ q' i)
    {n' n : ℕ} (hnn : M n' n) :
    indexedVariation q' v' 0 (q' n') = indexedVariation q v 0 (q n) :=
  le_antisymm (indexedVariation_le_of_match hM1 hlt hv hq0 hnn)
    (indexedVariation_le_of_match (M := fun a b => M b a) hM2
      (fun i i' j j' hi hj => (hlt i' i j' j hi hj).symm)
      (fun a b hab => (hv b a hab).symm) hq0' hnn)

/-- The shift of an edge index by a lattice vector. -/
def edgeAdd (z : Vertex) (e : EdgeIndex) : EdgeIndex := (e.1 + z, e.2)

theorem edgeHead_edgeAdd (z : Vertex) (e : EdgeIndex) :
    edgeHead (edgeAdd z e) = edgeHead e + z := by
  by_cases h : e.2 = 0 <;> simp only [edgeHead, edgeAdd, h, ↓reduceIte] <;> abel

theorem shiftEdge_edgeAdd (z : Vertex) (e : EdgeIndex) : shiftEdge z (edgeAdd z e) = e := by
  simp only [shiftEdge, edgeAdd, add_sub_cancel_right]

theorem edgeAdd_shiftEdge (z : Vertex) (e : EdgeIndex) : edgeAdd z (shiftEdge z e) = e := by
  simp only [shiftEdge, edgeAdd, sub_add_cancel]

/-- Reindexing the edge sum by translation. -/
theorem tsum_edgeAdd (z : Vertex) (f : EdgeIndex → ℝ) :
    ∑' e, f (edgeAdd z e) = ∑' e, f e := by
  let g : EdgeIndex ≃ EdgeIndex :=
    { toFun := edgeAdd z
      invFun := shiftEdge z
      left_inv := shiftEdge_edgeAdd z
      right_inv := edgeAdd_shiftEdge z }
  exact g.tsum_eq f

end AhlbergHoffman.A2.PartB.CornerFlux
