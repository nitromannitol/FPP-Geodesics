/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.ContactLatticeCut
public import AhlbergHoffman.A2.PartB.LateAux.ContactLatticeSegments
public import AhlbergHoffman.A2.PartB.LateAux.Sector

/-! # The sector side at a late contact with the lower boundary -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman.Planar

/-- Removing a common initial segment does not change the boundary line. -/
theorem lineOfRays_suffix_of_le_split {L U : ℕ → ℤ × ℤ}
    (hroot : L 0 = U 0) (hne : L ≠ U) {k : ℕ} (hk : k ≤ splitIndex L U) :
    lineOfRays (fun n => L (k + n)) (fun n => U (k + n)) = lineOfRays L U := by
  have hs := splitIndex_spec hroot hne
  have hsplit : splitIndex (fun n => L (k + n)) (fun n => U (k + n)) =
      splitIndex L U - k := by
    apply splitIndex_eq
    · intro n hn
      exact hs.1 (k + n) (by omega)
    · simpa only [show k + (splitIndex L U - k + 1) = splitIndex L U + 1 by omega]
        using hs.2
  funext n
  simp only [lineOfRays, hsplit]
  split_ifs <;> congr 1 <;> omega

/-- A ray starting on the common stem and ending in the closed end interval
lies in the closed sector. -/
theorem inSector_of_root_on_common_stem {ω : Config} (hω : IsMetricConfig ω)
    {L U g : ℕ → ℤ × ℤ} {v : ℤ × ℤ}
    (hL : L ∈ rays ω v) (hU : U ∈ rays ω v) (hLU : ¬ Coalesce L U)
    {k : ℕ} (hk : k ≤ splitIndex L U)
    (hg : g ∈ rays ω (L k)) (hsect : EndsIcc L U g) :
    ∀ n, InSector L U (g n) := by
  have hne : L ≠ U := fun he => hLU ⟨0, 0, fun n => by simp only [he, Nat.zero_add]⟩
  have hroot : L 0 = U 0 := hL.1.trans hU.1.symm
  let a := fun n => L (k + n)
  let b := fun n => U (k + n)
  have ha : a ∈ rays ω (L k) := R418.Trap.mem_rays_suffix hL k
  have hb : b ∈ rays ω (L k) := by
    rw [(splitIndex_spec hroot hne).1 k hk]
    exact R418.Trap.mem_rays_suffix hU k
  have hLa : Coalesce L a := coalesce_suffix L k
  have hUb : Coalesce U b := coalesce_suffix U k
  have hline : lineOfRays a b = lineOfRays L U :=
    lineOfRays_suffix_of_le_split hroot hne hk
  rcases hsect with hc | hc | ho
  · have he : g = a := eq_of_coalesce_of_mem_rays hω hg ha (PartA.coalesce_trans hc hLa)
    intro n
    exact Or.inl ⟨k + n, by rw [he]⟩
  · have he : g = b := eq_of_coalesce_of_mem_rays hω hg hb (PartA.coalesce_trans hc hUb)
    intro n
    exact Or.inr (Or.inl ⟨k + n, by rw [he]⟩)
  · have ho' : EndsCCW a g b :=
      (endsCCW_congr_right hUb).mp ((PartA.endsCCW_congr_coalesce_aux hLa).mp ho)
    intro n
    by_cases hnL : g n ∈ range L
    · exact Or.inl hnL
    by_cases hnU : g n ∈ range U
    · exact Or.inr (Or.inl hnU)
    have hoff : g n ∉ range a ∪ range b := by
      rintro (⟨t, ht⟩ | ⟨t, ht⟩)
      · exact hnL ⟨k + t, ht⟩
      · exact hnU ⟨k + t, ht⟩
    have hane : a ≠ b := fun he => hLU
      (PartA.coalesce_trans hLa (PartA.coalesce_trans
        ⟨0, 0, fun t => by simp only [he, Nat.zero_add]⟩ (PartA.coalesce_symmetric hUb)))
    have hag : a ≠ g := fun he => hnL ⟨k + n, by rw [← he]⟩
    have hgb : g ≠ b := fun he => hnU ⟨k + n, by rw [he]⟩
    have hat := Glue.treeLike_of_mem_rays hω.2.2 ha hb
    have hagt := Glue.treeLike_of_mem_rays hω.2.2 ha hg
    have hgbt := Glue.treeLike_of_mem_rays hω.2.2 hg hb
    have hap := Glue.isRay_planar hω.1 ha.2
    have hbp := Glue.isRay_planar hω.1 hb.2
    have hgp := Glue.isRay_planar hω.1 hg.2
    have hga0 := hg.1.trans ha.1.symm
    have hba0 := hb.1.trans ha.1.symm
    have htree := (PartA.endsCCW_iff_treeSBtw hap hgp hbp hga0 hba0
      hagt hgbt hat hane hag hgb).mp ho'
    have hside := (Transfer.treeSBtw_iff_isRightOf_of_disjoint_sides hap hgp hbp hga0 hba0
      hagt hgbt hat hane
      (not_isLeftOf_and_isRightOf_lineOfRays_of_treeLike hap hbp hba0.symm hat hane) hoff).mp htree
    rw [hline] at hside
    exact Or.inr (Or.inr hside)

/-- After the last band contact and after the fork, the first step off
the lower boundary is on the right side of the original sector line. -/
theorem isRightOf_first_step_after_late_lower_contact
    {L U S g : ℕ → ℤ × ℤ}
    (hL : Planar.IsRay squareLattice L)
    (hS : Planar.IsRay squareLattice S) (hg : Planar.IsRay squareLattice g)
    (hroot : L 0 = U 0) (hne : L ≠ U)
    {j c k : ℕ} (hjc : S j = L c) (hck : c < k)
    (hfork : splitIndex L U < k)
    (hcut : ∀ t, c < t → L t ∉ range S)
    (hg0 : g 0 = L k) (hgoff : ∀ n, 0 < n → g n ∉ range L)
    (hgS : Disjoint (range g) (range S)) (hLgS : EndsCCW L g S)
    (hg1U : g 1 ∉ range U) : IsRightOf (lineOfRays L U) (g 1) := by
  obtain ⟨a, ha, ha0, ha1, hSa, harange, hba⟩ :=
    exists_backward_ray_to_west hL hS hjc hck hcut
  let b := fun n => L (k + n)
  have hb : Planar.IsRay squareLattice b := isRay_shift hL k
  have hbg0 : b 0 = g 0 := by simpa only [b, Nat.add_zero] using hg0.symm
  have hab0 : a 0 = b 0 := by simpa only [b, Nat.add_zero] using ha0
  have hbgt : TreeLike b g := treeLike_of_avoiding_after_root hb hbg0 (by
    rintro n hn ⟨t, ht⟩
    exact hgoff n hn ⟨k + t, ht⟩)
  have hgat : TreeLike g a := PartA.treeLike_symm
    (treeLike_of_avoiding_after_root ha (ha0.trans hg0.symm) (by
      intro n hn hm
      rcases harange hm with hm | hm
      · exact hgoff n hn hm
      · exact disjoint_left.mp hgS ⟨n, rfl⟩ hm))
  have hba1 : b 1 ≠ a 1 := by
    rw [ha1]
    intro he
    have := hL.injective he
    omega
  have hbane : b ≠ a := fun he => hba1 (congrFun he 1)
  have hbgne : b ≠ g := fun he => hgoff 1 one_pos ⟨k + 1, congrFun he 1⟩
  have hgane : g ≠ a := fun he => hgoff 1 one_pos ⟨k - 1, ((congrFun he 1).trans ha1).symm⟩
  have hLb : Coalesce L b := coalesce_suffix L k
  have hbga : EndsCCW b g a :=
    (endsCCW_congr_right hSa).mp ((PartA.endsCCW_congr_coalesce_aux hLb).mp hLgS)
  have htree := (PartA.endsCCW_iff_treeSBtw hb hg ha hbg0.symm hab0 hbgt hgat hba
    hbane hbgne hgane).mp hbga
  have hg1off : g 1 ∉ range b ∪ range a := by
    rintro (⟨n, hn⟩ | hm)
    · exact hgoff 1 one_pos ⟨k + n, hn⟩
    · rcases harange hm with hm | hm
      · exact hgoff 1 one_pos hm
      · exact disjoint_left.mp hgS ⟨1, rfl⟩ hm
  have hsep := not_isLeftOf_and_isRightOf_lineOfRays_of_treeLike hb ha hab0.symm hba hbane
  have hside := (Transfer.treeSBtw_iff_isRightOf_of_disjoint_sides hb hg ha hbg0.symm hab0
    hbgt hgat hba hbane hsep hg1off).mp htree
  have hsplit : splitIndex b a = 0 := splitIndex_eq (by
    intro n hn
    have hn0 : n = 0 := by omega
    subst n
    exact hab0.symm) hba1
  have hzero : lineOfRays b a 0 = L k := by
    have h := lineOfRays_natCast b a 0
    simp only [Int.natCast_zero, hsplit, Nat.add_zero] at h
    exact h.trans ha0
  have hneg : lineOfRays b a (-1) = L (k + 1) := by
    have h := lineOfRays_neg b a (n := 1) (by decide)
    simp only [Int.natCast_one, hsplit, Nat.zero_add] at h
    exact h
  have hpos : lineOfRays b a 1 = L (k - 1) := by
    have h := lineOfRays_natCast b a 1
    simp only [Int.natCast_one, hsplit, Nat.zero_add] at h
    exact h.trans ha1
  have hoffline : g 1 ∉ range (lineOfRays b a) :=
    fun hm => hg1off (range_lineOfRays_subset b a hm)
  have hturn := (Transfer.isRightOf_iff_of_disjoint_sides
    (isLine_lineOfRays hb ha hab0.symm hba hbane) hsep
    (n := 0) (y := g 1) (by rw [hzero, ← hg0]; exact hg.adj 0) hoffline).mp hside
  norm_num only at hturn
  rw [hzero, hneg, hpos] at hturn
  let t : ℤ := -((k - splitIndex L U : ℕ) : ℤ)
  have ht0 : lineOfRays L U t = L k := by
    rw [lineOfRays_neg' hroot hne]
    congr 1
    omega
  have htm : lineOfRays L U (t - 1) = L (k + 1) := by
    rw [show t - 1 = -((k - splitIndex L U + 1 : ℕ) : ℤ) by dsimp [t]; omega,
      lineOfRays_neg' hroot hne]
    congr 1
    omega
  have htp : lineOfRays L U (t + 1) = L (k - 1) := by
    rw [show t + 1 = -((k - splitIndex L U - 1 : ℕ) : ℤ) by dsimp [t]; omega,
      lineOfRays_neg' hroot hne]
    congr 1
    omega
  apply IsRightNeighbor.isRightOf (n := t)
  refine ⟨?_, ?_, ?_⟩
  · rw [ht0, ← hg0]
    exact hg.adj 0
  · intro hm
    rcases range_lineOfRays_subset L U hm with hm | hm
    · exact hgoff 1 one_pos hm
    · exact hg1U hm
  · rwa [ht0, htm, htp]

end AhlbergHoffman.A2.PartB.Late
