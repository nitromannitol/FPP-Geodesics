/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.ContactCoreUpper

/-! # Cutting the west ray at the boundary's last band contact -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman.Planar

/-- The last boundary index in the west ray exists when the intersection
is finite and the two rays have a common root. -/
theorem exists_last_boundary_contact_with_west {L S : ℕ → ℤ × ℤ}
    (hL : Planar.IsRay squareLattice L) (hroot : L 0 = S 0)
    (hfin : (range S ∩ range L).Finite) :
    ∃ j c, S j = L c ∧ ∀ t, c < t → L t ∉ range S := by
  have hindices : (L ⁻¹' (range S ∩ range L)).Finite :=
    hfin.preimage hL.injective.injOn
  obtain ⟨c, hc, hmax⟩ := Set.exists_max_image (L ⁻¹' (range S ∩ range L)) id hindices
    ⟨0, ⟨0, hroot.symm⟩, ⟨0, rfl⟩⟩
  obtain ⟨⟨j, hj⟩, -⟩ := hc
  refine ⟨j, c, hj, fun t hct ht => ?_⟩
  have hle := hmax t ⟨ht, ⟨t, rfl⟩⟩
  exact (not_le_of_gt hct) hle

/-- A common root is the only meeting if one ray avoids the other after
that root. -/
theorem treeLike_of_avoiding_after_root {a b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hroot : a 0 = b 0)
    (hoff : ∀ n, 0 < n → b n ∉ range a) : TreeLike a b := by
  intro i j hij
  have hj : j = 0 := by
    by_contra hj
    exact hoff j (Nat.pos_of_ne_zero hj) ⟨i, hij⟩
  subst j
  have hi : i = 0 := ha.injective (hij.trans hroot.symm)
  subst i
  refine ⟨rfl, fun k hk => ?_⟩
  have hk0 : k = 0 := by omega
  subst k
  exact hroot

/-- Cutting at the last boundary index lying on `S` gives a rooted pair,
even when the preceding boundary segment returns to the band. -/
theorem treeLike_cut_of_boundary_avoids
    {S L : ℕ → ℤ × ℤ} (hS : Planar.IsRay squareLattice S)
    {j c : ℕ} (hjc : S j = L c)
    (hoff : ∀ k, c < k → L k ∉ range S) :
    TreeLike (fun n => S (j + n)) (fun n => L (c + n)) ∧
      (fun n => S (j + n)) ≠ (fun n => L (c + n)) := by
  have ha := isRay_shift hS j
  have hroot : (fun n => S (j + n)) 0 = (fun n => L (c + n)) 0 := by
    simpa only [Nat.add_zero] using hjc
  have havoid : ∀ n, 0 < n → L (c + n) ∉ range (fun n => S (j + n)) := by
    rintro n hn ⟨m, hm⟩
    exact hoff _ (by omega) ⟨j + m, hm⟩
  refine ⟨treeLike_of_avoiding_after_root ha hroot havoid, ?_⟩
  intro he
  exact havoid 1 one_pos ⟨1, congrFun he 1⟩

/-- The side comparison forces contact with the retained boundary tail,
not merely with the entire boundary. -/
theorem exists_contact_after_west_cut
    {L S g r : ℕ → ℤ × ℤ}
    (hL : Planar.IsRay squareLattice L) (hS : Planar.IsRay squareLattice S)
    (hg : Planar.IsRay squareLattice g) (hr : Planar.IsRay squareLattice r)
    (hgr : g 0 = r 0) (hLgS : EndsCCW L g S) (hSrL : EndsCCW S r L)
    (hgS : Disjoint (range g) (range S))
    (hrL : Disjoint (range r) (range L)) (hrS : Disjoint (range r) (range S))
    {j c : ℕ} (hjc : S j = L c)
    (hoff : ∀ k, c < k → L k ∉ range S) :
    ∃ i k, c ≤ k ∧ g i = L k := by
  by_contra hno
  have hgL : Disjoint (range g) (range (fun n => L (c + n))) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨i, rfl⟩ ⟨n, hn⟩
    exact hno ⟨i, c + n, by omega, hn.symm⟩
  let a := fun n => S (j + n)
  let b := fun n => L (c + n)
  have ha : Planar.IsRay squareLattice a := isRay_shift hS j
  have hb : Planar.IsRay squareLattice b := isRay_shift hL c
  have hroot : b 0 = a 0 := by simpa only [a, b, Nat.add_zero] using hjc.symm
  obtain ⟨hab, hne⟩ := treeLike_cut_of_boundary_avoids hS hjc hoff
  have hSa : Coalesce S a := ⟨j, 0, fun n => by simp only [a, Nat.zero_add]⟩
  have hLb : Coalesce L b := ⟨c, 0, fun n => by simp only [b, Nat.zero_add]⟩
  have hba : range b ⊆ range L := by rintro z ⟨n, rfl⟩; exact ⟨c + n, rfl⟩
  have has : range a ⊆ range S := by rintro z ⟨n, rfl⟩; exact ⟨j + n, rfl⟩
  have hsider := endsCCW_iff_isRightOf_of_disjoint ha hb hr hroot hab hne
    (hrS.mono_right has) (hrL.mono_right hba)
  have hsideg := endsCCW_iff_isRightOf_of_disjoint ha hb hg hroot hab hne
    (hgS.mono_right has) hgL
  have harb : EndsCCW a r b :=
    (endsCCW_congr_right hLb).mp ((PartA.endsCCW_congr_coalesce_aux hSa).mp hSrL)
  have hagb : EndsCCW a g b := by
    apply hsideg.mpr
    rw [hgr]
    exact hsider.mp harb
  have hSgL : EndsCCW S g L :=
    (PartA.endsCCW_congr_coalesce_aux hSa).mpr ((endsCCW_congr_right hLb).mpr hagb)
  exact EndsCCW.not_swap hSgL.rotate hLgS.rotate

/-- The upper orientation of the retained-tail contact argument. -/
theorem exists_contact_after_west_cut_upper
    {U S g r : ℕ → ℤ × ℤ}
    (hU : Planar.IsRay squareLattice U) (hS : Planar.IsRay squareLattice S)
    (hg : Planar.IsRay squareLattice g) (hr : Planar.IsRay squareLattice r)
    (hgr : g 0 = r 0) (hSgU : EndsCCW S g U) (hUrS : EndsCCW U r S)
    (hgS : Disjoint (range g) (range S))
    (hrU : Disjoint (range r) (range U)) (hrS : Disjoint (range r) (range S))
    {j c : ℕ} (hjc : S j = U c)
    (hoff : ∀ k, c < k → U k ∉ range S) :
    ∃ i k, c ≤ k ∧ g i = U k := by
  by_contra hno
  let a := fun n => U (c + n)
  let b := fun n => S (j + n)
  have hUa : Coalesce U a := ⟨c, 0, fun n => by simp only [a, Nat.zero_add]⟩
  have hSb : Coalesce S b := ⟨j, 0, fun n => by simp only [b, Nat.zero_add]⟩
  have hgA : Disjoint (range g) (range a) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨i, rfl⟩ ⟨n, hn⟩
    exact hno ⟨i, c + n, by omega, hn.symm⟩
  have harb : EndsCCW a r b :=
    (endsCCW_congr_right hSb).mp ((PartA.endsCCW_congr_coalesce_aux hUa).mp hUrS)
  have hbga : EndsCCW b g a :=
    (endsCCW_congr_right hUa).mp ((PartA.endsCCW_congr_coalesce_aux hSb).mp hSgU)
  obtain ⟨i, k, -, hik⟩ := exists_contact_after_west_cut (isRay_shift hU c) (isRay_shift hS j)
    hr hg hgr.symm harb hbga
    (hrS.mono_right (by rintro z ⟨n, rfl⟩; exact ⟨j + n, rfl⟩)) hgA
    (hgS.mono_right (by rintro z ⟨n, rfl⟩; exact ⟨j + n, rfl⟩))
    (j := 0) (c := 0) (by simpa only [Nat.add_zero] using hjc) (by
      rintro n hn ⟨t, ht⟩
      exact hoff (c + n) (by omega) ⟨j + t, ht⟩)
  exact disjoint_left.mp hrU ⟨i, rfl⟩ ⟨c + k, hik.symm⟩

/-- A ray from a late boundary vertex, backwards along the boundary to
its last band contact and then along the west ray. -/
theorem exists_backward_ray_to_west
    {L S : ℕ → ℤ × ℤ} (hL : Planar.IsRay squareLattice L)
    (hS : Planar.IsRay squareLattice S) {j c k : ℕ}
    (hjc : S j = L c) (hck : c < k)
    (hoff : ∀ t, c < t → L t ∉ range S) :
    ∃ a : ℕ → ℤ × ℤ, Planar.IsRay squareLattice a ∧
      a 0 = L k ∧ a 1 = L (k - 1) ∧ Coalesce S a ∧
      range a ⊆ range L ∪ range S ∧
      TreeLike (fun n => L (k + n)) a := by
  let m := k - c
  let a : ℕ → ℤ × ℤ := fun n =>
    if n ≤ m then L (k - n) else S (j + (n - m))
  have hpre : ∀ n ≤ m, a n = L (k - n) := fun n hn => ite_eq_left hn
  have htail : ∀ n, a (m + n) = S (j + n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.add_zero, hpre m le_rfl, show k - m = c by omega, Nat.add_zero]
      exact hjc.symm
    · rw [show a (m + n) = S (j + (m + n - m)) from ite_eq_right (by omega)]
      rw [Nat.add_sub_cancel_left]
  have hadj : ∀ n, squareLattice.Adj (a n) (a (n + 1)) := by
    intro n
    by_cases hn : n < m
    · rw [hpre n hn.le, hpre (n + 1) (by omega)]
      have hs := (hL.adj (k - (n + 1))).symm
      rwa [show k - (n + 1) + 1 = k - n by omega] at hs
    · rw [show n = m + (n - m) by omega, htail,
        show m + (n - m) + 1 = m + (n - m + 1) by omega, htail]
      exact hS.adj _
  have htail_off : ∀ n > m, a n ∉ range (fun t => L (k - t)) ∩
      {z | ∃ t ≤ m, z = L (k - t)} := by
    rintro n hn ⟨-, t, ht, he⟩
    have hnval : a n = S (j + (n - m)) := ite_eq_right (by omega)
    by_cases htm : t < m
    · exact hoff (k - t) (by omega) ⟨j + (n - m), hnval.symm.trans he⟩
    · have htm' : t = m := by omega
      subst t
      have hcval : a n = S j := by
        rw [he, show k - m = c by omega, ← hjc]
      have := hS.injective (hnval.symm.trans hcval)
      omega
  have hinj : Function.Injective a := by
    intro n t he
    by_cases hn : n ≤ m <;> by_cases ht : t ≤ m
    · rw [hpre n hn, hpre t ht] at he
      have := hL.injective he
      omega
    · exact False.elim (htail_off t (by omega)
        ⟨⟨n, (hpre n hn).symm.trans he⟩, n, hn, he.symm.trans (hpre n hn)⟩)
    · exact False.elim (htail_off n (by omega)
        ⟨⟨t, (hpre t ht).symm.trans he.symm⟩, t, ht, he.trans (hpre t ht)⟩)
    · have hnval : a n = S (j + (n - m)) := ite_eq_right (by omega)
      have htval : a t = S (j + (t - m)) := ite_eq_right (by omega)
      have := hS.injective (hnval.symm.trans (he.trans htval))
      omega
  have ha0 : a 0 = L k := by rw [hpre 0 (Nat.zero_le _), Nat.sub_zero]
  have hrange : range a ⊆ range L ∪ range S := by
    rintro z ⟨n, rfl⟩
    by_cases hn : n ≤ m
    · exact Or.inl ⟨k - n, (hpre n hn).symm⟩
    · exact Or.inr ⟨j + (n - m), (ite_eq_right hn).symm⟩
  refine ⟨a, ⟨hadj, hinj⟩, ha0, ?_, ?_, hrange, ?_⟩
  · rw [hpre 1 (by omega)]
  · exact ⟨j, m, fun n => (htail n).symm⟩
  · intro n t he
    have ht : t ≤ m := by
      by_contra ht
      have htv : a t = S (j + (t - m)) := ite_eq_right ht
      exact hoff (k + n) (by omega) ⟨j + (t - m), htv.symm.trans he.symm⟩
    rw [hpre t ht] at he
    have hi := hL.injective he
    have hn0 : n = 0 := by omega
    have ht0 : t = 0 := by omega
    subst n
    subst t
    exact ⟨rfl, fun t ht => by
      have ht0 : t = 0 := by omega
      subst t
      simpa only [Nat.add_zero] using ha0.symm⟩

end AhlbergHoffman.A2.PartB.Late
