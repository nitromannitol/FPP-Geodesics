/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.EndOrder.Basic
public import AhlbergHoffman.A2.PartC.WedgeAux.EndOrder.Annulus

/-! # The order at last visits beyond the branching vertices -/

@[expose] public section

open Filter SimpleGraph
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC

theorem isRay_shift {a : ℕ → ℤ × ℤ} (ha : Planar.IsRay squareLattice a) (k : ℕ) :
    Planar.IsRay squareLattice (fun i => a (k + i)) := by
  refine ⟨fun i => ?_, fun i j he => Nat.add_left_cancel (ha.injective he)⟩
  simpa only [Nat.add_assoc] using ha.adj (k + i)

theorem argCCW_lastVisits_of_treeSBtw {a g b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hg : Planar.IsRay squareLattice g)
    (hb : Planar.IsRay squareLattice b) (hga : g 0 = a 0) (hba : b 0 = a 0)
    (hag : TreeLike a g) (hgb : TreeLike g b) (hab : TreeLike a b)
    (hne : a ≠ b) (hag' : a ≠ g) (hgb' : g ≠ b) (htree : TreeSBtw a g b)
    {M n ka kg kb : ℕ} (hn : 0 < n)
    (hM : splitIndex a b < M ∧ splitIndex a g < M ∧ splitIndex g b < M)
    (hka : M < ka) (hkg : M < kg) (hkb : M < kb)
    (hva : IsLastVisit a n ka) (hvg : IsLastVisit g n kg) (hvb : IsLastVisit b n kb) :
    ArgCCW ⟨((a ka).1 : ℝ), ((a ka).2 : ℝ)⟩ ⟨((g kg).1 : ℝ), ((g kg).2 : ℝ)⟩
      ⟨((b kb).1 : ℝ), ((b kb).2 : ℝ)⟩ := by
  have hr : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨hac, han⟩ := IsLastVisit.boundary ha.adj hva
  obtain ⟨hgc, hgn⟩ := IsLastVisit.boundary hg.adj hvg
  obtain ⟨hbc, hbn⟩ := IsLastVisit.boundary hb.adj hvb
  obtain ⟨s, -, -, has⟩ := exists_sqPt_eq hr 0 hac han
  rw [zero_add] at has
  obtain ⟨lg, hlg0, hlg8, hgs⟩ := exists_sqPt_eq hr s hgc hgn
  obtain ⟨L, hL0, hL8, hbs⟩ := exists_sqPt_eq hr s hbc hbn
  obtain ⟨lg, rfl⟩ := Int.eq_ofNat_of_zero_le hlg0
  obtain ⟨L, rfl⟩ := Int.eq_ofNat_of_zero_le hL0
  have hlg : 0 < lg := by
    by_contra h
    have he : a ka = g kg := by rw [← has, ← hgs, show lg = 0 by omega]; simp only [Nat.cast_zero, add_zero]
    exact hag.ne_of_lt_left hga.symm hag' (by omega) he
  have hL : 0 < L := by
    by_contra h
    have he : a ka = b kb := by rw [← has, ← hbs, show L = 0 by omega]; simp only [Nat.cast_zero, add_zero]
    exact hab.ne_of_lt_left hba.symm hne (by omega) he
  have hneq : L ≠ lg := by
    intro he
    have he' : g kg = b kb := by rw [← hbs, ← hgs, he]
    exact hgb.ne_of_lt_left (hga.trans hba.symm) hgb' (by omega) he'
  have horder : L < lg := by
    by_contra horder
    have hlgL : lg < L := lt_of_le_of_ne (not_lt.1 horder) hneq.symm
    let K := M + ka + kg + kb + 3
    obtain ⟨R, hnR, hR, hRa, hRg, hRb⟩ := exists_enclosing_square a g b K n (by omega)
    obtain ⟨ta, hain, hac', han'⟩ := exists_exit ha R (hRa 0 (Nat.zero_le K))
    obtain ⟨tg, hgin, hgc', hgn'⟩ := exists_exit hg R (hRg 0 (Nat.zero_le K))
    obtain ⟨tb, hbin, hbc', hbn'⟩ := exists_exit hb R (hRb 0 (Nat.zero_le K))
    have hta : K < ta := by
      by_contra h
      exact han' (hRa ta (by omega))
    have htg : K < tg := by
      by_contra h
      exact hgn' (hRg tg (by omega))
    have htb : K < tb := by
      by_contra h
      exact hbn' (hRb tb (by omega))
    obtain ⟨S, LA, lG, hlG, hlGLA, hLA8, hbS, haS, hgS⟩ :=
      ordered_exit_of_treeSBtw ha hg hb hga hba hag hgb hab hne hag' hgb' htree hR hM
        (by omega) (by omega) (by omega) hain hgin hbin hac' hgc' hbc' han' hgn' hbn'
    have hag_tail : ∀ i j, a (ka + i) ≠ g (kg + j) := fun i j =>
      hag.ne_of_lt_left hga.symm hag' (by omega)
    have hgb_tail : ∀ i j, g (kg + i) ≠ b (kb + j) := fun i j =>
      hgb.ne_of_lt_left (hga.trans hba.symm) hgb' (by omega)
    have hab_tail : ∀ i j, a (ka + i) ≠ b (kb + j) := fun i j =>
      hab.ne_of_lt_left hba.symm hne (by omega)
    have hout : ∀ (f : ℕ → ℤ × ℤ) k, IsLastVisit f n k →
        ∀ i, 0 < i → ¬ InClosedBox n (f (k + i)) := by
      intro f k hk i hi hmem
      have := hk.2 (k + i) (by omega)
      have := inClosedBox_iff_max_abs_le.1 hmem
      omega
    have hea : ka + (ta - ka) = ta := by dsimp only [K] at hta; omega
    have heg : kg + (tg - kg) = tg := by dsimp only [K] at htg; omega
    have heb : kb + (tb - kb) = tb := by dsimp only [K] at htb; omega
    exact annulus_not_reverse (s := s) (S := S) (L := L) (lg := lg) (LA := LA) (lG := lG)
      (ta := ta - ka) (tg := tg - kg) (tb := tb - kb) (isRay_shift ha ka) (isRay_shift hg kg) (isRay_shift hb kb)
      hag_tail hgb_tail hab_tail hr hnR hlg hlgL hL8 hlG hlGLA hLA8
      (by simpa only [Nat.add_zero] using has.symm)
      (by simpa only [Nat.add_zero] using hgs.symm)
      (by simpa only [Nat.add_zero] using hbs.symm)
      (hout a ka hva) (hout g kg hvg) (hout b kb hvb)
      (fun i hi => hain (ka + i) (by dsimp only [K] at hta; omega))
      (fun i hi => hgin (kg + i) (by dsimp only [K] at htg; omega))
      (fun i hi => hbin (kb + i) (by dsimp only [K] at htb; omega))
      (by dsimp only [K] at hta; omega) (by dsimp only [K] at htg; omega)
      (by dsimp only [K] at htb; omega)
      (by simpa only [hea] using haS) (by simpa only [heg] using hgS)
      (by simpa only [heb] using hbS)
  rw [← has, ← hgs, ← hbs]
  exact (argCCW_iff_sbtw_latticeAngle (sqPt_ne_zero hr _) (sqPt_ne_zero hr _)
    (sqPt_ne_zero hr _)).2
      ((sbtw_latticeAngle_sqPt hr (s := s) (s₁ := s + L) (s₂ := s + lg)
        (by omega) (by omega) (by omega)).cyclic_right)

theorem endsCCW_of_treeSBtw {a g b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hg : Planar.IsRay squareLattice g)
    (hb : Planar.IsRay squareLattice b) (hga : g 0 = a 0) (hba : b 0 = a 0)
    (hag : TreeLike a g) (hgb : TreeLike g b) (hab : TreeLike a b)
    (hne : a ≠ b) (hag' : a ≠ g) (hgb' : g ≠ b) (htree : TreeSBtw a g b) :
    EndsCCW a g b := by
  let M := splitIndex a b + splitIndex a g + splitIndex g b + 1
  have hM : splitIndex a b < M ∧ splitIndex a g < M ∧ splitIndex g b < M := by
    dsimp only [M]
    omega
  obtain ⟨R, -, hR, hRa, hRg, hRb⟩ := exists_enclosing_square a g b (M + 1) 0 le_rfl
  refine eventually_atTop.2 ⟨R.toNat, fun n hn => ?_⟩
  have hRn : R ≤ (n : ℤ) := by omega
  have hn' : 0 < n := by omega
  have hin : ∀ (f : ℕ → ℤ × ℤ), (∀ i ≤ M + 1, InBox R (f i)) →
      ∀ i ≤ M + 1, InClosedBox n (f i) := by
    intro f hf i hi
    have h := hf i hi
    unfold InBox at h
    unfold InClosedBox
    omega
  obtain ⟨ka, hva⟩ := exists_isLastVisit ha (hin a hRa 0 (Nat.zero_le _))
  obtain ⟨kg, hvg⟩ := exists_isLastVisit hg (hin g hRg 0 (Nat.zero_le _))
  obtain ⟨kb, hvb⟩ := exists_isLastVisit hb (hin b hRb 0 (Nat.zero_le _))
  have hk : ∀ (f : ℕ → ℤ × ℤ) k, IsLastVisit f n k → InClosedBox n (f (M + 1)) → M < k := by
    intro f k hv hi
    by_contra hk
    have := hv.2 (M + 1) (by omega)
    have := inClosedBox_iff_max_abs_le.1 hi
    omega
  exact ⟨ka, kg, kb, hva, hvg, hvb, argCCW_lastVisits_of_treeSBtw ha hg hb hga hba hag hgb hab
    hne hag' hgb' htree hn' hM (hk a ka hva (hin a hRa _ le_rfl))
    (hk g kg hvg (hin g hRg _ le_rfl)) (hk b kb hvb (hin b hRb _ le_rfl)) hva hvg hvb⟩

end AhlbergHoffman.A2.PartC
