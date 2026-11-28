/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.NonAlternationAuxLines
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
import Mathlib.Tactic.Order

/-!
# Non-alternation for two disjoint connected vertex sets

Two simple lines in the respective sets are joined by a shortest lattice path.
The resulting rooted rays retain the given ends. The two rays in the second
set share the connecting prefix; the interval property of rooted ray codes
contradicts alternating circular order.
-/

@[expose] public section

open Filter Set SimpleGraph

namespace AhlbergHoffman.A2.PartA

open Planar

theorem cyc_alternate_mem_interval {α : Type*} [LinearOrder α] {a b c d : α}
    (h₁ : Cyc a b c) (h₂ : Cyc a c d) :
    c ∈ Icc b d ∨ a ∈ Icc d b := by
  rcases h₁ with ⟨h₁, h₂'⟩ | ⟨h₁, h₂'⟩ | ⟨h₁, h₂'⟩ <;>
    rcases h₂ with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  all_goals first
    | (left; constructor <;> order)
    | (right; constructor <;> order)

theorem not_endsCCW_of_disjoint_connected_sets
    {S T : Set (ℤ × ℤ)} (hST : Disjoint S T)
    (hS : ∀ u ∈ S, ∀ v ∈ S, ∃ p : squareLattice.Walk u v, ∀ z ∈ p.support, z ∈ S)
    (hT : ∀ u ∈ T, ∀ v ∈ T, ∃ p : squareLattice.Walk u v, ∀ z ∈ p.support, z ∈ T)
    {g : Fin 4 → ℕ → ℤ × ℤ}
    (hg : ∀ i, Planar.IsRay squareLattice (g i))
    (h02 : (range (g 0) ∩ range (g 2)).Finite)
    (h13 : (range (g 1) ∩ range (g 3)).Finite)
    (h012 : EndsCCW (g 0) (g 1) (g 2)) (h023 : EndsCCW (g 0) (g 2) (g 3))
    (h0 : ∀ᶠ k in atTop, g 0 k ∈ S) (h1 : ∀ᶠ k in atTop, g 1 k ∈ T)
    (h2 : ∀ᶠ k in atTop, g 2 k ∈ S) (h3 : ∀ᶠ k in atTop, g 3 k ∈ T) : False := by
  obtain ⟨ℓ, hℓ, hℓS, hcℓ0, hcℓ2⟩ := exists_line_in_of_connected_rays hS (hg 0) (hg 2) h02 h0 h2
  obtain ⟨m, hm, hmT, hcm1, hcm3⟩ := exists_line_in_of_connected_rays hT (hg 1) (hg 3) h13 h1 h3
  have hdisj : ∀ i j, ℓ i ≠ m j := by
    intro i j he
    exact Set.disjoint_left.mp hST (hℓS i) (he ▸ hmT j)
  obtain ⟨q⟩ := squareLattice_connected.preconnected (ℓ 0) (m 0)
  obtain ⟨u, ⟨i, rfl⟩, v, ⟨j, rfl⟩, p, hp, _, hpA, hpB⟩ :=
    exists_path_between_sets (S := univ) (A := range ℓ) (B := range m)
      ⟨ℓ 0, ⟨0, rfl⟩, m 0, ⟨0, rfl⟩, q, fun _ _ => mem_univ _⟩
  let a : ℕ → ℤ × ℤ := fun n => ℓ (i - n)
  let b : ℕ → ℤ × ℤ := fun n => ℓ (i + n)
  let c : ℕ → ℤ × ℤ := fun n => m (j - n)
  let d : ℕ → ℤ × ℤ := fun n => m (j + n)
  let f₁ := prependRay p c
  let f₃ := prependRay p d
  have ha : Planar.IsRay squareLattice a := isRay_line_neg hℓ i
  have hb : Planar.IsRay squareLattice b := isRay_line_pos hℓ i
  have hc : Planar.IsRay squareLattice c := isRay_line_neg hm j
  have hd : Planar.IsRay squareLattice d := isRay_line_pos hm j
  have ha0 : a 0 = ℓ i := by simp only [a, Nat.cast_zero, sub_zero]
  have hb0 : b 0 = ℓ i := by simp only [b, Nat.cast_zero, add_zero]
  have hc0 : c 0 = m j := by simp only [c, Nat.cast_zero, sub_zero]
  have hd0 : d 0 = m j := by simp only [d, Nat.cast_zero, add_zero]
  have hcoff : ∀ n, 0 < n → c n ∉ p.support := by
    intro n hn hz
    obtain ⟨k, hk, hklen⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hkL := hpB k hklen ⟨j - n, hk.symm⟩
    rw [hkL, Walk.getVert_length] at hk
    have := hm.injective hk
    omega
  have hdoff : ∀ n, 0 < n → d n ∉ p.support := by
    intro n hn hz
    obtain ⟨k, hk, hklen⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hkL := hpB k hklen ⟨j + n, hk.symm⟩
    rw [hkL, Walk.getVert_length] at hk
    have := hm.injective hk
    omega
  have hf₁ : Planar.IsRay squareLattice f₁ := isRay_prependRay hp hc hc0 hcoff
  have hf₃ : Planar.IsRay squareLattice f₃ := isRay_prependRay hp hd hd0 hdoff
  have hf₁0 : f₁ 0 = a 0 := (prependRay_zero p c).trans ha0.symm
  have hf₃0 : f₃ 0 = a 0 := (prependRay_zero p d).trans ha0.symm
  have hba0 : b 0 = a 0 := hb0.trans ha0.symm
  have habmeet : ∀ k l, a k = b l → k = 0 ∧ l = 0 := fun _ _ he => line_rays_meet_only_zero hℓ i he
  have hameet : ∀ (e : ℕ → ℤ × ℤ), (∀ n, ∃ t, e n = m t) →
      ∀ k l, a k = prependRay p e l → k = 0 ∧ l = 0 := by
    intro e he k l heq
    apply meet_prependRay_only_zero ha ha0 (fun t ht hz => ?_) (fun k l heq => ?_) heq
    · obtain ⟨n, hn⟩ := hz
      exact hpA t ht ⟨i - n, hn⟩
    · obtain ⟨t, ht⟩ := he l
      exact hdisj (i - k) t (heq.trans ht)
  have hbmeet : ∀ (e : ℕ → ℤ × ℤ), (∀ n, ∃ t, e n = m t) →
      ∀ k l, b k = prependRay p e l → k = 0 ∧ l = 0 := by
    intro e he k l heq
    apply meet_prependRay_only_zero hb hb0 (fun t ht hz => ?_) (fun k l heq => ?_) heq
    · obtain ⟨n, hn⟩ := hz
      exact hpA t ht ⟨i + n, hn⟩
    · obtain ⟨t, ht⟩ := he l
      exact hdisj (i + k) t (heq.trans ht)
  have hacmeet := hameet c (fun n => ⟨j - n, rfl⟩)
  have hadmeet := hameet d (fun n => ⟨j + n, rfl⟩)
  have hbcmeet := hbmeet c (fun n => ⟨j - n, rfl⟩)
  have hbdmeet := hbmeet d (fun n => ⟨j + n, rfl⟩)
  have hab := treeLike_of_meet_only_zero hba0.symm habmeet
  have hac := treeLike_of_meet_only_zero hf₁0.symm hacmeet
  have hcb := treeLike_of_meet_only_zero (hf₁0.trans hba0.symm)
    (fun k l he => let h := hbcmeet l k he.symm; ⟨h.2, h.1⟩)
  have hbd := treeLike_of_meet_only_zero (hba0.trans hf₃0.symm) hbdmeet
  have had := treeLike_of_meet_only_zero hf₃0.symm hadmeet
  have ne_of_meet : ∀ {a b : ℕ → ℤ × ℤ},
      (∀ k l, a k = b l → k = 0 ∧ l = 0) → a ≠ b := by
    intro a b h he
    have := (h 1 1 (congrFun he 1)).1
    omega
  have hca : Coalesce a (g 0) := coalesce_trans (coalesce_line_neg ℓ i) hcℓ0
  have hcb' : Coalesce b (g 2) := coalesce_trans (coalesce_line_pos ℓ i) hcℓ2
  have hcc : Coalesce f₁ (g 1) := coalesce_trans
    ⟨p.length, 0, fun n => by simpa only [zero_add] using prependRay_tail p hc0 n⟩
    (coalesce_trans (coalesce_line_neg m j) hcm1)
  have hcd : Coalesce f₃ (g 3) := coalesce_trans
    ⟨p.length, 0, fun n => by simpa only [zero_add] using prependRay_tail p hd0 n⟩
    (coalesce_trans (coalesce_line_pos m j) hcm3)
  have ho₁ := endsCCW_of_coalesce (hg 0) (hg 1) (hg 2) ha hf₁ hb
    (coalesce_symmetric hca) (coalesce_symmetric hcc) (coalesce_symmetric hcb') h012
  have ho₂ := endsCCW_of_coalesce (hg 0) (hg 2) (hg 3) ha hb hf₃
    (coalesce_symmetric hca) (coalesce_symmetric hcb') (coalesce_symmetric hcd) h023
  have ht₁ := treeSBtw_of_endsCCW ha hf₁ hb hf₁0 hba0 hac hcb hab
    (ne_of_meet habmeet) (ne_of_meet hacmeet) (ne_of_meet hbcmeet).symm ho₁
  have ht₂ := treeSBtw_of_endsCCW ha hb hf₃ hba0 hf₃0 hab hbd had
    (ne_of_meet hadmeet) (ne_of_meet habmeet) (ne_of_meet hbdmeet) ho₂
  have hprefix : ∀ n ≤ p.length, f₁ n = f₃ n := by
    intro n hn
    exact (prependRay_prefix p c hn).trans (prependRay_prefix p d hn).symm
  have exclude : ∀ {e : ℕ → ℤ × ℤ}, Planar.IsRay squareLattice e → e 0 = a 0 →
      (∀ n, e n ∈ range ℓ) →
      ¬ (rayCode f₁ ≤ rayCode e ∧ rayCode e ≤ rayCode f₃) ∧
      ¬ (rayCode f₃ ≤ rayCode e ∧ rayCode e ≤ rayCode f₁) := by
    intro e he he0 heℓ
    have hroot : e 0 = f₁ 0 := he0.trans hf₁0.symm
    have hroot' : e 0 = f₃ 0 := he0.trans hf₃0.symm
    have hlast : f₁ p.length = m j := by
      exact (by simpa only [add_zero] using prependRay_tail p hc0 0 : f₁ p.length = c 0).trans hc0
    have hlast' : f₃ p.length = m j := by
      exact (by simpa only [add_zero] using prependRay_tail p hd0 0 : f₃ p.length = d 0).trans hd0
    constructor
    · rintro ⟨hle, hle'⟩
      have hpref := eq_of_rayCode_mem_Icc hf₁.adj he.adj hroot hprefix hle hle'
      obtain ⟨t, ht⟩ := heℓ p.length
      exact hdisj t j (ht.trans ((hpref _ le_rfl).trans hlast))
    · rintro ⟨hle, hle'⟩
      have hpref := eq_of_rayCode_mem_Icc hf₃.adj he.adj hroot'
        (fun n hn => (hprefix n hn).symm) hle hle'
      obtain ⟨t, ht⟩ := heℓ p.length
      exact hdisj t j (ht.trans ((hpref _ le_rfl).trans hlast'))
  have haexclude := exclude ha rfl (fun n => ⟨i - n, rfl⟩)
  have hbexclude := exclude hb hba0 (fun n => ⟨i + n, rfl⟩)
  rcases cyc_alternate_mem_interval ht₁ ht₂ with h | h
  · exact hbexclude.1 h
  · exact haexclude.2 h

end AhlbergHoffman.A2.PartA
