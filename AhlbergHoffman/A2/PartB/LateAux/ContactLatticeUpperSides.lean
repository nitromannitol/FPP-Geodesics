/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.ContactLatticeSides

/-! # The sector side at a late contact with the upper boundary -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman.Planar

/-- The upper departure has the orientation of the upper arm in
`lineOfRays L U`. The frame is not reflected in this side calculation. -/
theorem isRightOf_first_step_after_late_upper_contact
    {L U S g : ℕ → ℤ × ℤ}
    (hU : Planar.IsRay squareLattice U)
    (hS : Planar.IsRay squareLattice S) (hg : Planar.IsRay squareLattice g)
    {j c k : ℕ} (hjc : S j = U c) (hck : c < k)
    (hfork : splitIndex L U < k)
    (hcut : ∀ t, c < t → U t ∉ range S)
    (hg0 : g 0 = U k) (hgoff : ∀ n, 0 < n → g n ∉ range U)
    (hgS : Disjoint (range g) (range S)) (hSgU : EndsCCW S g U)
    (hg1L : g 1 ∉ range L) : IsRightOf (lineOfRays L U) (g 1) := by
  obtain ⟨a, ha, ha0, ha1, hSa, harange, hba⟩ :=
    exists_backward_ray_to_west hU hS hjc hck hcut
  let b := fun n => U (k + n)
  have hb : Planar.IsRay squareLattice b := isRay_shift hU k
  have hag0 : a 0 = g 0 := ha0.trans hg0.symm
  have hba0 : b 0 = a 0 := by simpa only [b, Nat.add_zero] using ha0.symm
  have hagt : TreeLike a g := treeLike_of_avoiding_after_root ha hag0 (by
    intro n hn hm
    rcases harange hm with hm | hm
    · exact hgoff n hn hm
    · exact disjoint_left.mp hgS ⟨n, rfl⟩ hm)
  have hgbt : TreeLike g b := PartA.treeLike_symm
    (treeLike_of_avoiding_after_root hb (by simpa only [b, Nat.add_zero] using hg0.symm) (by
      rintro n hn ⟨t, ht⟩
      exact hgoff n hn ⟨k + t, ht⟩))
  have habt : TreeLike a b := PartA.treeLike_symm hba
  have hab1 : a 1 ≠ b 1 := by
    rw [ha1]
    intro he
    have := hU.injective he
    omega
  have habne : a ≠ b := fun he => hab1 (congrFun he 1)
  have hagne : a ≠ g := fun he => hgoff 1 one_pos ⟨k - 1, ha1.symm.trans (congrFun he 1)⟩
  have hgbne : g ≠ b := fun he => hgoff 1 one_pos ⟨k + 1, (congrFun he 1).symm⟩
  have hUb : Coalesce U b := coalesce_suffix U k
  have hagb : EndsCCW a g b :=
    (endsCCW_congr_right hUb).mp ((PartA.endsCCW_congr_coalesce_aux hSa).mp hSgU)
  have htree := (PartA.endsCCW_iff_treeSBtw ha hg hb hag0.symm hba0 hagt hgbt habt
    habne hagne hgbne).mp hagb
  have hg1off : g 1 ∉ range a ∪ range b := by
    rintro (hm | ⟨n, hn⟩)
    · rcases harange hm with hm | hm
      · exact hgoff 1 one_pos hm
      · exact disjoint_left.mp hgS ⟨1, rfl⟩ hm
    · exact hgoff 1 one_pos ⟨k + n, hn⟩
  have hsep := not_isLeftOf_and_isRightOf_lineOfRays_of_treeLike ha hb hba0.symm habt habne
  have hside := (Transfer.treeSBtw_iff_isRightOf_of_disjoint_sides ha hg hb hag0.symm hba0
    hagt hgbt habt habne hsep hg1off).mp htree
  have hsplit : splitIndex a b = 0 := splitIndex_eq (by
    intro n hn
    have hn0 : n = 0 := by omega
    subst n
    exact hba0.symm) hab1
  have hzero : lineOfRays a b 0 = U k := by
    have h := lineOfRays_natCast a b 0
    simp only [Int.natCast_zero, hsplit, Nat.add_zero] at h
    exact h
  have hneg : lineOfRays a b (-1) = U (k - 1) := by
    have h := lineOfRays_neg a b (n := 1) (by decide)
    simp only [Int.natCast_one, hsplit, Nat.zero_add] at h
    exact h.trans ha1
  have hpos : lineOfRays a b 1 = U (k + 1) := by
    have h := lineOfRays_natCast a b 1
    simp only [Int.natCast_one, hsplit, Nat.zero_add] at h
    exact h
  have hoffline : g 1 ∉ range (lineOfRays a b) :=
    fun hm => hg1off (range_lineOfRays_subset a b hm)
  have hturn := (Transfer.isRightOf_iff_of_disjoint_sides
    (isLine_lineOfRays ha hb hba0.symm habt habne) hsep
    (n := 0) (y := g 1) (by rw [hzero, ← hg0]; exact hg.adj 0) hoffline).mp hside
  norm_num only at hturn
  rw [hzero, hneg, hpos] at hturn
  let t : ℤ := (k - splitIndex L U : ℕ)
  have ht0 : lineOfRays L U t = U k := by
    rw [lineOfRays_natCast]
    congr 1
    omega
  have htm : lineOfRays L U (t - 1) = U (k - 1) := by
    rw [show t - 1 = ((k - splitIndex L U - 1 : ℕ) : ℤ) by dsimp [t]; omega,
      lineOfRays_natCast]
    congr 1
    omega
  have htp : lineOfRays L U (t + 1) = U (k + 1) := by
    rw [show t + 1 = ((k - splitIndex L U + 1 : ℕ) : ℤ) by
      simp only [t, Nat.cast_add, Nat.cast_one],
      lineOfRays_natCast]
    congr 1
    omega
  apply IsRightNeighbor.isRightOf (n := t)
  refine ⟨?_, ?_, ?_⟩
  · rw [ht0, ← hg0]
    exact hg.adj 0
  · intro hm
    rcases range_lineOfRays_subset L U hm with hm | hm
    · exact hg1L hm
    · exact hgoff 1 one_pos hm
  · rwa [ht0, htm, htp]

end AhlbergHoffman.A2.PartB.Late
