/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAuxPlanar
public import AhlbergHoffman.A2.PartA.NonAlternationAuxPaths

public section

open Filter Set SimpleGraph

namespace AhlbergHoffman.A2.Prescribed

open Planar PartA

/-- Attach a tail to one branch without changing either prescribed branch. -/
theorem sideTest_attach {a b q : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (_hb : Planar.IsRay squareLattice b)
    (hq : Planar.IsRay squareLattice q) (hab : TreeLike a b)
    {i : ℕ} (hq0 : q 0 = a i)
    (hoff : ∀ n, 0 < n → q n ∉ range a ∪ range b) :
    ∃ g, Planar.IsRay squareLattice g ∧ g 0 = a 0 ∧
      TreeLike a g ∧ TreeLike b g ∧ Coalesce g q := by
  let p := seqWalk a ha.adj 0 i
  have hp : p.IsPath := isPath_seqWalk a ha.adj 0 i
    (fun j _ k _ he => ha.injective (by simpa only [zero_add] using he))
  have hlen : p.length = i := length_seqWalk a ha.adj 0 i
  have hget (j : ℕ) (hj : j ≤ i) : p.getVert j = a j := by
    rw [p.getVert_eq_support_getElem (by omega : j ≤ p.length)]
    simp only [p, support_seqWalk, List.getElem_map, List.getElem_range, zero_add]
  have hp0 : q 0 = a (0 + i) := by simpa using hq0
  have hqoff : ∀ n, 0 < n → q n ∉ p.support := by
    intro n hn hz
    obtain ⟨j, hj, hj'⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    exact hoff n hn (Or.inl ⟨j, (hget j (by omega)).symm.trans hj⟩)
  let g := prependRay p q
  have hpre (j : ℕ) (hj : j ≤ i) : g j = a j := by
    rw [show g j = p.getVert j from prependRay_prefix p q (by omega), hget j hj]
  have htail (j : ℕ) (hj : i < j) : g j = q (j - i) := by
    exact (ite_eq_right (by omega : ¬ j ≤ p.length)).trans (by rw [hlen])
  have hga : TreeLike a g := by
    intro j k he
    by_cases hk : k ≤ i
    · rw [hpre k hk] at he
      have hjk := ha.injective he
      refine ⟨hjk, fun l hl => ?_⟩
      exact (hpre l (by omega)).symm
    · exact False.elim (hoff (k - i) (by omega)
        (Or.inl ⟨j, he.trans (htail k (by omega))⟩))
  have hgb : TreeLike b g := by
    intro j k he
    by_cases hk : k ≤ i
    · have hjk := hab k j ((hpre k hk).symm.trans he.symm)
      refine ⟨hjk.1.symm, fun l hl => ?_⟩
      exact (hjk.2 l (by omega)).symm.trans (hpre l (by omega)).symm
    · exact False.elim (hoff (k - i) (by omega)
        (Or.inr ⟨j, he.trans (htail k (by omega))⟩))
  exact ⟨g, isRay_prependRay hp hq hp0 hqoff,
    prependRay_zero p q, hga, hgb, ⟨p.length, 0, fun n => by
      simpa using prependRay_tail p hp0 n⟩⟩

/-- A ray meeting two rooted branches finitely can be given a compatible finite prefix. -/
theorem sideTest_root_tail {a b h : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hb : Planar.IsRay squareLattice b)
    (hh : Planar.IsRay squareLattice h) (hab : TreeLike a b) (hba : b 0 = a 0)
    (hfin : (range h ∩ (range a ∪ range b)).Finite) :
    ∃ g, Planar.IsRay squareLattice g ∧ g 0 = a 0 ∧
      TreeLike a g ∧ TreeLike g b ∧ Coalesce g h := by
  have hout : ∀ᶠ n in atTop, h n ∉ range h ∩ (range a ∪ range b) :=
    hh.tendsto_cofinite hfin.compl_mem_cofinite
  obtain ⟨N, hN⟩ := hout.exists_forall_of_atTop
  let t := fun n => h (N + n)
  have ht : Planar.IsRay squareLattice t :=
    ⟨fun n => hh.adj (N + n), fun j k he => by
      have := hh.injective he; omega⟩
  have htOff (n : ℕ) : t n ∉ range a ∪ range b := by
    intro hz
    exact hN (N + n) (by omega) ⟨⟨N + n, rfl⟩, hz⟩
  obtain ⟨p⟩ := squareLattice_connected.preconnected (a 0) (t 0)
  obtain ⟨u, hu, v, ⟨j, rfl⟩, p, hp, -, hpA, hpB⟩ :=
    exists_path_between_sets (S := univ) (A := range a ∪ range b) (B := range t)
      ⟨a 0, Or.inl ⟨0, rfl⟩, t 0, ⟨0, rfl⟩, p, fun _ _ => trivial⟩
  let e := fun n => t (j + n)
  have he : Planar.IsRay squareLattice e :=
    ⟨fun n => ht.adj (j + n), fun k l hkl => by
      have := ht.injective hkl; omega⟩
  have he0 : e 0 = t j := by simp [e]
  have heOff : ∀ n, 0 < n → e n ∉ p.support := by
    intro n hn hz
    obtain ⟨k, hk', hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hkB := hpB k hk ⟨j + n, hk'.symm⟩
    have heq : e n = t j := by rw [← hk', hkB, Walk.getVert_length]
    have := ht.injective heq
    change j + n = j at this
    omega
  let q := prependRay p e
  have hq : Planar.IsRay squareLattice q := isRay_prependRay hp he he0 heOff
  have hq0 : q 0 = u := prependRay_zero p e
  have hqOff : ∀ n, 0 < n → q n ∉ range a ∪ range b := by
    intro n hn hz
    by_cases hn' : n ≤ p.length
    · have hpre : q n = p.getVert n := prependRay_prefix p e hn'
      have := hpA n hn' (hpre ▸ hz)
      omega
    · have htail : q n = e (n - p.length) := ite_eq_right hn'
      exact htOff _ (htail ▸ hz)
  have hqh : Coalesce q h := ⟨p.length, N + j, fun n => by
    rw [show q (p.length + n) = e n from prependRay_tail p he0 n]
    simp [e, t, Nat.add_assoc]⟩
  rcases hu with ⟨i, hui⟩ | ⟨i, hui⟩
  · obtain ⟨g, hg, hg0, hag, hbg, hcoal⟩ :=
      sideTest_attach ha hb hq hab (hq0.trans hui.symm) hqOff
    exact ⟨g, hg, hg0, hag, treeLike_symm hbg, coalesce_trans hcoal hqh⟩
  · obtain ⟨g, hg, hg0, hbg, hag, hcoal⟩ :=
      sideTest_attach hb ha hq (treeLike_symm hab) (hq0.trans hui.symm) (by
        intro n hn; simpa only [union_comm] using hqOff n hn)
    exact ⟨g, hg, hg0.trans hba, hag, treeLike_symm hbg, coalesce_trans hcoal hqh⟩

/-- Tail predicates are invariant under equality after independent finite shifts. -/
theorem sideTest_eventually_coalesce {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h)
    (P : ℤ × ℤ → Prop) :
    (∀ᶠ n in atTop, P (g n)) ↔ ∀ᶠ n in atTop, P (h n) := by
  obtain ⟨i, j, hij⟩ := hc
  constructor
  · intro hg
    obtain ⟨N, hN⟩ := hg.exists_forall_of_atTop
    filter_upwards [eventually_ge_atTop (j + N)] with n hn
    have he := hij (n - j)
    rw [Nat.add_sub_of_le (by omega : j ≤ n)] at he
    rw [← he]
    exact hN _ (by omega)
  · intro hh
    obtain ⟨N, hN⟩ := hh.exists_forall_of_atTop
    filter_upwards [eventually_ge_atTop (i + N)] with n hn
    have he := hij (n - i)
    rw [Nat.add_sub_of_le (by omega : i ≤ n)] at he
    rw [he]
    exact hN _ (by omega)

end AhlbergHoffman.A2.Prescribed
