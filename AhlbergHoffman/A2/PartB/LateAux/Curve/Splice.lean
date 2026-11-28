/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.EndWedge.Splice
public import AhlbergHoffman.A2.PartA.CyclicOrderAuxPlanar

/-!
# Attaching a disjoint lattice ray to a rooted pair

A finite path is cut at its last contact with the two boundary rays, then
at its first contact with the third ray. No geodesicity is required.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman.Planar

private theorem exists_rooted_ray_of_avoiding_walk
    {a b k : ℕ → ℤ × ℤ} (ha : Planar.IsRay squareLattice a)
    (hk : Planar.IsRay squareLattice k) (hab : TreeLike a b) {K : ℕ}
    (r : grid.Walk (a K) (k 0)) (hr : r.IsPath)
    (hravoid : ∀ j, 0 < j → j ≤ r.length → r.getVert j ∉ range a ∪ range b)
    (hka : Disjoint (range k) (range a)) (hkb : Disjoint (range k) (range b)) :
    ∃ q : ℕ → ℤ × ℤ, Planar.IsRay squareLattice q ∧ q 0 = a 0 ∧
      TreeLike a q ∧ TreeLike q b ∧ Coalesce q k := by
  have hr0 : ∀ j ≤ 0, r.getVert j ∉ range k := by
    intro j hj
    have hj0 : j = 0 := by omega
    rw [hj0, SimpleGraph.Walk.getVert_zero]
    intro hm
    exact disjoint_left.mp hka hm ⟨K, rfl⟩
  obtain ⟨d, I, J, hI0, hI, hd0, hd, hpre, htail⟩ :=
    Transfer.exists_planar_ray_of_walk_to_ray r hr hk ⟨0, rfl⟩ 0 hr0
  have hdoff : ∀ n, 0 < n → d n ∉ range a ∪ range b := by
    intro n hn
    by_cases hnI : n < I
    · rw [hpre n hnI]
      exact hravoid n hn (by omega)
    · have he : d n = k (J + (n - I)) := by
        rw [← htail (n - I), Nat.add_sub_of_le (by omega)]
      rw [he]
      rintro (hm | hm)
      · exact disjoint_left.mp hka ⟨_, rfl⟩ hm
      · exact disjoint_left.mp hkb ⟨_, rfl⟩ hm
  let q : ℕ → ℤ × ℤ := fun n => if n ≤ K then a n else d (n - K)
  have hqpre : ∀ n ≤ K, q n = a n := fun n hn => ite_eq_left hn
  have hqtail : ∀ n, q (K + n) = d n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.add_zero, hqpre K le_rfl, hd0]
    · exact (ite_eq_right (by omega)).trans (by rw [Nat.add_sub_cancel_left])
  have hqadj : ∀ n, squareLattice.Adj (q n) (q (n + 1)) := by
    intro n
    by_cases hn : n < K
    · rw [hqpre n hn.le, hqpre (n + 1) (by omega)]
      exact ha.adj n
    · have hnK : K ≤ n := by omega
      rw [show n = K + (n - K) by omega, hqtail,
        show K + (n - K) + 1 = K + (n - K + 1) by omega, hqtail]
      exact hd.adj _
  have hqoff : ∀ n, K < n → q n ∉ range a ∪ range b := by
    intro n hn
    rw [show n = K + (n - K) by omega, hqtail]
    exact hdoff _ (by omega)
  have hqinj : Function.Injective q := by
    intro i j he
    by_cases hi : i ≤ K <;> by_cases hj : j ≤ K
    · rw [hqpre i hi, hqpre j hj] at he
      exact ha.injective he
    · exact False.elim (hqoff j (by omega) (Or.inl ⟨i, (hqpre i hi).symm.trans he⟩))
    · exact False.elim (hqoff i (by omega) (Or.inl ⟨j, (hqpre j hj).symm.trans he.symm⟩))
    · rw [show i = K + (i - K) by omega, hqtail,
        show j = K + (j - K) by omega, hqtail] at he
      have hh := hd.injective he
      omega
  refine ⟨q, ⟨hqadj, hqinj⟩, hqpre 0 (Nat.zero_le _), ?_, ?_, ?_⟩
  · intro i j he
    have hj : j ≤ K := by
      by_contra hj
      exact hqoff j (by omega) (Or.inl ⟨i, he⟩)
    have hij : i = j := ha.injective (he.trans (hqpre j hj))
    refine ⟨hij, fun n hn => ?_⟩
    exact (hqpre n (by omega)).symm
  · intro i j he
    have hi : i ≤ K := by
      by_contra hi
      exact hqoff i (by omega) (Or.inr ⟨j, he.symm⟩)
    obtain ⟨hij, hpreab⟩ := hab i j ((hqpre i hi).symm.trans he)
    exact ⟨hij, fun n hn => (hqpre n (by omega)).trans (hpreab n hn)⟩
  · refine ⟨K + I, J, fun n => ?_⟩
    rw [Nat.add_assoc, hqtail, htail]

/-- A simple ray disjoint from a rooted pair can be represented in the same
rooted tree, preserving its tail. -/
theorem exists_rooted_ray_treeLike_of_disjoint
    {a b k : ℕ → ℤ × ℤ} (ha : Planar.IsRay squareLattice a)
    (hb : Planar.IsRay squareLattice b) (hk : Planar.IsRay squareLattice k)
    (hroot : b 0 = a 0) (hab : TreeLike a b)
    (hka : Disjoint (range k) (range a)) (hkb : Disjoint (range k) (range b)) :
    ∃ q : ℕ → ℤ × ℤ, Planar.IsRay squareLattice q ∧ q 0 = a 0 ∧
      TreeLike a q ∧ TreeLike q b ∧ Coalesce q k := by
  classical
  obtain ⟨p₀⟩ := (Glue.grid_eq_squareLattice ▸ squareLattice_connected).preconnected (a 0) (k 0)
  let p := p₀.bypass
  have hp : p.IsPath := p₀.bypass_isPath
  let S := (Finset.range (p.length + 1)).filter fun i => p.getVert i ∈ range a ∪ range b
  have hS0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, SimpleGraph.Walk.getVert_zero]
    exact ⟨by omega, Or.inl ⟨0, rfl⟩⟩
  let I := S.max' ⟨0, hS0⟩
  have hIS : I ∈ S := Finset.max'_mem S ⟨0, hS0⟩
  have hI : I ≤ p.length ∧ p.getVert I ∈ range a ∪ range b := by
    simpa only [S, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] using hIS
  have hlast : ∀ j, I < j → j ≤ p.length → p.getVert j ∉ range a ∪ range b := by
    intro j hj hjp hjmem
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjmem⟩
    have hjI := Finset.le_max' S j hjS
    exact (not_le_of_gt hj) hjI
  have hdrop : ∀ j, 0 < j → j ≤ (p.drop I).length →
      (p.drop I).getVert j ∉ range a ∪ range b := by
    intro j hj hjp
    rw [SimpleGraph.Walk.drop_getVert]
    rw [SimpleGraph.Walk.drop_length] at hjp
    exact hlast _ (by omega) (by omega)
  rcases hI.2 with ⟨K, hK⟩ | ⟨K, hK⟩
  · exact exists_rooted_ray_of_avoiding_walk ha hk hab ((p.drop I).copy hK.symm rfl)
      (by simpa only [SimpleGraph.Walk.isPath_copy] using hp.drop I)
      (by simpa only [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.length_copy] using hdrop)
      hka hkb
  · obtain ⟨q, hq, hq0, hbq, hqa, hqk⟩ :=
      exists_rooted_ray_of_avoiding_walk hb hk (PartA.treeLike_symm hab)
        ((p.drop I).copy hK.symm rfl)
        (by simpa only [SimpleGraph.Walk.isPath_copy] using hp.drop I)
        (by simpa only [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.length_copy, union_comm] using hdrop)
        hkb hka
    exact ⟨q, hq, hq0.trans hroot, PartA.treeLike_symm hqa, PartA.treeLike_symm hbq, hqk⟩

end AhlbergHoffman.A2.PartB.Late
