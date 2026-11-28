/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.PartA.EndOrderAuxMain
public import AhlbergHoffman.A2.PartA.LabelAuxOrder
public import AhlbergHoffman.A2.Core.Ends
public import AhlbergHoffman.Infra.Planar.Lattice

/-!
# Inserting an end into a counterclockwise list: the cut at the first member

A counterclockwise list `L₀ :: M` of ends is the same as a list `M` that is increasing for the cut
order `a < b :↔ EndsCCW L₀ a b` (every other member is placed after `L₀`), together with pairwise
non-coalescence. An end that is comparable with every member of `M` is inserted at its position in
the cut order.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.Faces

/-- Coalescence is symmetric. -/
theorem ccwInsert_coalesce_symm {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : Coalesce h g := by
  obtain ⟨a, b, ht⟩ := hc
  exact ⟨b, a, fun t => (ht t).symm⟩

/-- Triples that are increasing for the cut order at `d` are counterclockwise. -/
theorem ccwInsert_endsCCW_of_cut {a b c d : ℕ → ℤ × ℤ} (hab : EndsCCW d a b)
    (hbc : EndsCCW d b c) : EndsCCW a b c := by
  have h1 : EndsCCW b c d := hbc.rotate
  have h2 : EndsCCW b d a := hab.rotate.rotate
  exact (PartA.endsCCW_trans h1 h2).rotate.rotate

/-- A list whose tail is increasing for the cut order at its head, with pairwise distinct ends, is a
counterclockwise list of ends. -/
theorem ccwInsert_isCCWEndList_cons {L₀ : ℕ → ℤ × ℤ} {M : List (ℕ → ℤ × ℤ)}
    (hnc : (L₀ :: M).Pairwise fun g h => ¬ Coalesce g h) (hM : M.Pairwise (EndsCCW L₀)) :
    IsCCWEndList (L₀ :: M) := by
  refine ⟨hnc, fun i j k hij hjk hk => ?_⟩
  rw [List.pairwise_iff_getElem] at hM
  simp only [List.length_cons] at hk
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rcases i with _ | i'
  · simpa using hM j' k' (by omega) (by omega) (by omega)
  · simpa using ccwInsert_endsCCW_of_cut (hM i' j' (by omega) (by omega) (by omega))
      (hM j' k' (by omega) (by omega) (by omega))

/-- The tail of a counterclockwise list of ends is increasing for the cut order at its head. -/
theorem ccwInsert_pairwise_of_isCCWEndList {L₀ : ℕ → ℤ × ℤ} {M : List (ℕ → ℤ × ℤ)}
    (h : IsCCWEndList (L₀ :: M)) : M.Pairwise (EndsCCW L₀) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact h.endsCCW (i := 0) (j := i + 1) (k := j + 1) (by omega) (by omega) (by simp; omega)

/-- An end comparable with every member of a list that is increasing for the cut order at `L₀` is
inserted at a position of the list so that it stays increasing. -/
theorem ccwInsert_exists_insertIdx_pairwise {L₀ g : ℕ → ℤ × ℤ} :
    ∀ M : List (ℕ → ℤ × ℤ), M.Pairwise (EndsCCW L₀) →
      (∀ h ∈ M, EndsCCW L₀ g h ∨ EndsCCW L₀ h g) →
      ∃ p : ℕ, p ≤ M.length ∧ (M.insertIdx p g).Pairwise (EndsCCW L₀)
  | [], _, _ => ⟨0, le_rfl, by simp⟩
  | h :: M, hM, htot => by
    have hM' := List.pairwise_cons.mp hM
    rcases htot h List.mem_cons_self with hgh | hhg
    · refine ⟨0, by simp, ?_⟩
      rw [List.insertIdx_zero, List.pairwise_cons]
      refine ⟨fun m hm => ?_, hM⟩
      rcases List.mem_cons.mp hm with hmh | hm
      · rw [hmh]
        exact hgh
      · exact PartA.endsCCW_trans hgh (hM'.1 m hm)
    · obtain ⟨p, hp, hpw⟩ := ccwInsert_exists_insertIdx_pairwise M hM'.2
        (fun m hm => htot m (List.mem_cons_of_mem _ hm))
      refine ⟨p + 1, by simpa using hp, ?_⟩
      rw [List.insertIdx_succ_cons, List.pairwise_cons]
      refine ⟨fun m hm => ?_, hpw⟩
      rcases List.mem_cons.mp ((List.perm_insertIdx g M hp).subset hm) with hmg | hm'
      · rw [hmg]
        exact hhg
      · exact hM'.1 m hm'

/-- **Insertion into a counterclockwise list** (the proof of
`exists_insertIdx_isCCWEndList`). -/
theorem ccwInsert_exists (L : List (ℕ → ℤ × ℤ)) (g : ℕ → ℤ × ℤ)
    (hL : ∀ h ∈ L, Planar.IsRay Planar.squareLattice h) (hg : Planar.IsRay Planar.squareLattice g)
    (hLfin : L.Pairwise fun h h' => (range h ∩ range h').Finite)
    (hgfin : ∀ h ∈ L, (range g ∩ range h).Finite) (hccw : IsCCWEndList L)
    (hne : ∀ h ∈ L, ¬ Coalesce g h) :
    ∃ j : ℕ, j ≤ L.length ∧ (L = [] ∨ 1 ≤ j) ∧ IsCCWEndList (L.insertIdx j g) := by
  rcases L with _ | ⟨L₀, M⟩
  · exact ⟨0, le_rfl, Or.inl rfl, by simpa using IsCCWEndList.singleton g⟩
  · have htot : ∀ h ∈ M, EndsCCW L₀ g h ∨ EndsCCW L₀ h g := fun h hh =>
      PartA.endsCCW_or_endsCCW_of_finite_intersections (hL L₀ (by simp)) hg
        (hL h (List.mem_cons_of_mem _ hh))
        (by rw [Set.inter_comm]; exact hgfin L₀ (by simp)) (hgfin h (List.mem_cons_of_mem _ hh))
        ((List.pairwise_cons.mp hLfin).1 h hh)
    obtain ⟨p, hp, hpw⟩ := ccwInsert_exists_insertIdx_pairwise M
      (ccwInsert_pairwise_of_isCCWEndList hccw) htot
    refine ⟨p + 1, by simpa using hp, Or.inr (by omega), ?_⟩
    have hperm := List.perm_insertIdx g (L₀ :: M) (i := p + 1) (by simpa using hp)
    have hnc : ((L₀ :: M).insertIdx (p + 1) g).Pairwise fun g h => ¬ Coalesce g h := by
      refine (hperm.pairwise_iff fun {x y} hxy hyx => hxy (ccwInsert_coalesce_symm hyx)).mpr ?_
      exact List.pairwise_cons.mpr ⟨hne, hccw.pairwise⟩
    rw [List.insertIdx_succ_cons] at hnc ⊢
    exact ccwInsert_isCCWEndList_cons hnc hpw

end AhlbergHoffman.A2.Faces
