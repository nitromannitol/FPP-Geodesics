/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.Sides
public import AhlbergHoffman.R418.Trap.Walk

/-!
# Circular order tested by a finite path

The proof of `Planar.treeSBtw_iff_of_turns` only uses simplicity of the testing
sequence up to the vertex being tested. We record that finite version here.
The sequence may continue as any adjacent walk after that vertex.
-/

@[expose] public section

open SimpleGraph AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC

theorem treeSBtw_iff_of_turns_finite {n : ℕ} {a g b : ℕ → ℤ × ℤ} (ha : Planar.IsRay squareLattice a)
    (hg : ∀ k, squareLattice.Adj (g k) (g (k + 1)))
    (hg_inj : ∀ i j, i ≤ n → j ≤ n → g i = g j → i = j) (hb : Planar.IsRay squareLattice b) (hga : g 0 = a 0) (hba : b 0 = a 0)
    (hne : a ≠ b) (hag' : a ≠ g) (hgb' : g ≠ b) (S : ℤ × ℤ → Prop) (O : Set (ℤ × ℤ))
    (hwalk : ∀ u v (p : squareLattice.Walk u v), (∀ x ∈ p.support, x ∉ O) → (S u ↔ S v))
    {K : ℕ}
    (hA : ∀ k, splitIndex a b < k → k ≤ K → ∀ y, squareLattice.Adj (a k) y → y ∉ O →
      (S y ↔ CcwSBtw (a (k + 1) - a k) (y - a k) (a (k - 1) - a k)))
    (hB : ∀ k, splitIndex a b < k → k ≤ K → ∀ y, squareLattice.Adj (b k) y → y ∉ O →
      (S y ↔ CcwSBtw (b (k - 1) - b k) (y - b k) (b (k + 1) - b k)))
    (hV : ∀ y, squareLattice.Adj (a (splitIndex a b)) y → y ∉ O →
      (S y ↔ CcwSBtw (a (splitIndex a b + 1) - a (splitIndex a b)) (y - a (splitIndex a b))
        (b (splitIndex a b + 1) - a (splitIndex a b))))
    (hstem : ∀ k < splitIndex a b, a k ∉ O) (hKag : splitIndex a g ≤ K) (hKgb : splitIndex g b ≤ K)
    (hnag : splitIndex a g < n) (hngb : splitIndex g b < n)
    (hgO : ∀ k, splitIndex a g < k → splitIndex g b < k → k ≤ n → g k ∉ O) :
    TreeSBtw a g b ↔ S (g n) := by
  have hseq : ∀ i j, i ≤ j → (∀ k, i ≤ k → k ≤ j → g k ∉ O) → (S (g i) ↔ S (g j)) := by
    intro i j hij hoff
    refine hwalk _ _ ((seqWalk g hg i (j - i)).copy rfl (by rw [Nat.add_sub_cancel' hij]))
      fun x hx => ?_
    rw [Walk.support_copy, mem_support_seqWalk_iff] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact hoff _ (by omega) (by omega)
  have sab := splitIndex_spec hba.symm hne
  have sag := splitIndex_spec hga.symm hag'
  have sgb := splitIndex_spec (hga.trans hba.symm) hgb'
  obtain ⟨d, hd⟩ : ∃ d, splitIndex a b = d := ⟨_, rfl⟩
  obtain ⟨p, hpd⟩ : ∃ p, splitIndex a g = p := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q, splitIndex g b = q := ⟨_, rfl⟩
  rw [hd] at sab
  rw [hpd] at sag
  rw [hqd] at sgb
  have hnp : p < n := by rw [← hpd]; exact hnag
  have hnq : q < n := by rw [← hqd]; exact hngb
  have hpK : p ≤ K := by rw [← hpd]; exact hKag
  have hqK : q ≤ K := by rw [← hqd]; exact hKgb
  have hoffg : ∀ k, p < k → q < k → k ≤ n → g k ∉ O := by
    intro k h1 h2 h3; exact hgO k (by rw [hpd]; exact h1) (by rw [hqd]; exact h2) h3
  have hcodes : ∀ {x y : ℕ → ℤ × ℤ} {k : ℕ}, (∀ n, squareLattice.Adj (x n) (x (n + 1))) →
      (∀ n, squareLattice.Adj (y n) (y (n + 1))) → (∀ i ≤ k, x i = y i) → x (k + 1) ≠ y (k + 1) →
      (rayCode x < rayCode y ↔ turnDigit x k < turnDigit y k) := by
    intro x y k hx hy h1 h2
    exact rayCode_lt_iff_of_split (fun i hi => turnDigit_eq_of_agree h1 hi)
      (turnDigit_ne_of hx hy h1 h2)
  have hcodes_ne : ∀ {x y : ℕ → ℤ × ℤ} {k : ℕ}, (∀ n, squareLattice.Adj (x n) (x (n + 1))) →
      (∀ n, squareLattice.Adj (y n) (y (n + 1))) → (∀ i ≤ k, x i = y i) → x (k + 1) ≠ y (k + 1) →
      rayCode x ≠ rayCode y := by
    intro x y k hx hy h1 h2 e
    exact turnDigit_ne_of hx hy h1 h2 (congrFun (toLex.injective e) k)
  rw [treeSBtw_iff_cyc]
  rcases lt_trichotomy d p with hdp | rfl | hpd'
  · -- case A: `g` leaves along the arm `a`, beyond the branch vertex
    have hqd' : q = d := by
      rw [← hqd]
      refine splitIndex_eq (fun k hk => ?_) ?_
      · rw [← sag.1 k (by omega), sab.1 k hk]
      · rw [← sag.1 (d + 1) (by omega)]; exact sab.2
    set w := a p
    have hw : g p = w := (sag.1 p le_rfl).symm
    have hy1 : g (p + 1) ∉ O := hoffg (p + 1) (by omega) (by omega) (by omega)
    have hyn : S (g (p + 1)) ↔ S (g n) :=
      hseq _ _ (by omega) fun k h1 h2 => hoffg k (by omega) (by omega) h2
    rw [← hyn]
    have hadj : squareLattice.Adj w (g (p + 1)) := by rw [← hw]; exact hg p
    rw [hA p (by rw [hd]; exact hdp) hpK (g (p + 1)) hadj hy1]
    -- the codes
    have hbg1 : ∀ i ≤ d, b i = g i := fun i hi => (sab.1 i hi).symm.trans (sag.1 i (by omega))
    have hbg2 : b (d + 1) ≠ g (d + 1) := fun e => sab.2 ((sag.1 (d + 1) (by omega)).trans e.symm)
    have hba1 : ∀ i ≤ d, b i = a i := fun i hi => (sab.1 i hi).symm
    have hbcomp : rayCode b < rayCode a ↔ rayCode b < rayCode g := by
      rw [hcodes (k := d) hb.adj ha.adj hba1 (Ne.symm sab.2),
        hcodes (k := d) hb.adj hg hbg1 hbg2, turnDigit_eq_of_agree sag.1 hdp]
    refine (cyc_iff_lt_of hbcomp (hcodes_ne (k := d) hb.adj ha.adj hba1 (Ne.symm sab.2))
      (hcodes_ne (k := d) hb.adj hg hbg1 hbg2)).trans
      ((hcodes ha.adj hg sag.1 sag.2).trans ?_)
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [turnDigit_succ, turnDigit_succ, hw, ← sag.1 p' (by omega)]
    simp only [Nat.add_sub_cancel]
    have hA := ha.adj (p' + 1)
    have hB : squareLattice.Adj (a (p' + 1)) (a p') := (ha.adj p').symm
    have hG : squareLattice.Adj w (g (p' + 1 + 1)) := by rw [← hw]; exact hg (p' + 1)
    apply fin4_arm
    · exact dirIndex_ne_of hA hG sag.2
    · exact dirIndex_ne_of hA hB (fun e => by have := ha.injective e; omega)
    · exact dirIndex_ne_of hG hB (fun e => by
        rw [show a p' = g p' from sag.1 p' (by omega)] at e
        have := hg_inj _ _ (by omega) (by omega) e; omega)
  · -- `p = d`
    rcases lt_or_ge d q with hdq | hqd''
    · -- case B: `g` leaves along the arm `b`, beyond the branch vertex
      set w := b q
      have hw : g q = w := sgb.1 q le_rfl
      have hy1 : g (q + 1) ∉ O := hoffg (q + 1) (by omega) (by omega) (by omega)
      have hyn : S (g (q + 1)) ↔ S (g n) :=
        hseq _ _ (by omega) fun k h1 h2 => hoffg k (by omega) (by omega) h2
      rw [← hyn]
      have hadj : squareLattice.Adj w (g (q + 1)) := by rw [← hw]; exact hg q
      rw [hB q (by rw [hd]; exact hdq) hqK (g (q + 1)) hadj hy1]
      have hacomp : rayCode a < rayCode g ↔ rayCode a < rayCode b := by
        rw [hcodes ha.adj hg sag.1 sag.2, hcodes ha.adj hb.adj sab.1 sab.2,
          turnDigit_eq_of_agree sgb.1 hdq]
      refine (cyc_rotate _ _ _).trans ((cyc_iff_lt_of hacomp
        (hcodes_ne ha.adj hg sag.1 sag.2) (hcodes_ne ha.adj hb.adj sab.1 sab.2)).trans
        ((hcodes hg hb.adj sgb.1 sgb.2).trans ?_))
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      rw [turnDigit_succ, turnDigit_succ, hw, sgb.1 q' (by omega)]
      simp only [Nat.add_sub_cancel]
      have hBn := hb.adj (q' + 1)
      have hB : squareLattice.Adj (b (q' + 1)) (b q') := (hb.adj q').symm
      have hG : squareLattice.Adj w (g (q' + 1 + 1)) := by rw [← hw]; exact hg (q' + 1)
      apply fin4_arm'
      · exact dirIndex_ne_of hB hG (fun e => by
          rw [← sgb.1 q' (by omega)] at e
          have := hg_inj _ _ (by omega) (by omega) e; omega)
      · exact dirIndex_ne_of hB hBn (fun e => by have := hb.injective e; omega)
      · exact dirIndex_ne_of hG hBn sgb.2
    · -- case C: `g` leaves at the branch vertex
      have hqd' : q = d := by
        apply le_antisymm hqd''
        by_contra hlt
        simp only [not_le] at hlt
        exact sgb.2 (by rw [← sag.1 (q + 1) (by omega), sab.1 (q + 1) (by omega)])
      have hgv : g d = a d := (sag.1 d le_rfl).symm
      have hbv : b d = a d := (sab.1 d le_rfl).symm
      have hy1 : g (d + 1) ∉ O := hoffg (d + 1) (by omega) (by omega) (by omega)
      have hyn : S (g (d + 1)) ↔ S (g n) :=
        hseq _ _ (by omega) fun k h1 h2 => hoffg k (by omega) (by omega) h2
      rw [← hyn]
      have hadj : squareLattice.Adj (a (splitIndex a b)) (g (d + 1)) := by
        rw [hd, ← hgv]; exact hg d
      rw [hV (g (d + 1)) hadj hy1, hd]
      have hag2 := hcodes ha.adj hg sag.1 sag.2
      have hgb2 := hcodes (k := d) hg hb.adj (fun i hi => sgb.1 i (by omega))
        (by rw [← hqd']; exact sgb.2)
      have hba2 := hcodes hb.adj ha.adj (fun i hi => (sab.1 i hi).symm) (Ne.symm sab.2)
      have hCyc : Cyc (rayCode a) (rayCode g) (rayCode b) ↔
          Cyc (turnDigit a d) (turnDigit g d) (turnDigit b d) := by
        unfold Cyc
        exact or_congr (and_congr hag2 hgb2) (or_congr (and_congr hgb2 hba2) (and_congr hba2 hag2))
      refine hCyc.trans ?_
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · have e : ∀ x : ℕ → ℤ × ℤ, turnDigit x 0 = dirIndex (x 1 - x 0) := fun x => by
          simp [turnDigit]
        subst hd0
        rw [e, e, e, hgv, hbv]
        simp only [Cyc, CcwSBtw, Fin.sbtw_iff, zero_add]
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [turnDigit_succ, turnDigit_succ, turnDigit_succ, hgv, hbv,
          ← sag.1 d' (by omega), ← sab.1 d' (by omega)]
        exact fin4_branch _ _ _ _
  · -- case D: `g` leaves the common stem before the branch vertex
    have hqp : q = p := by
      rw [← hqd]
      refine splitIndex_eq (fun k hk => ?_) ?_
      · rw [← sag.1 k hk, sab.1 k (by omega)]
      · rw [← sab.1 (p + 1) (by omega)]; exact Ne.symm sag.2
    have hy1 : g (p + 1) ∉ O := hoffg (p + 1) (by omega) (by omega) (by omega)
    have hyn : S (g (p + 1)) ↔ S (g n) :=
      hseq _ _ (by omega) fun k h1 h2 => hoffg k (by omega) (by omega) h2
    rw [← hyn]
    have hstem' : ∀ k, k < d → a k ∉ O := fun k hk => hstem k (by rw [hd]; exact hk)
    obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hside1 : S (g (p + 1)) ↔ S (a p) := by
      have h : squareLattice.Adj (g (p + 1)) (a p) := by
        rw [sag.1 p le_rfl]; exact (hg p).symm
      refine hwalk _ _ (Walk.cons h Walk.nil) fun x hx => ?_
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hy1
      · exact hstem' p (by omega)
    have hside2 : S (a p) ↔ S (a d') := by
      refine hwalk _ _ ((seqWalk a ha.adj p (d' - p)).copy rfl
        (by rw [Nat.add_sub_cancel' (by omega)])) fun x hx => ?_
      rw [Walk.support_copy, mem_support_seqWalk_iff] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      exact hstem' _ (by omega)
    rw [hside1, hside2]
    have hadj : squareLattice.Adj (a (splitIndex a b)) (a d') := by
      rw [hd, hd']; exact (ha.adj d').symm
    rw [hV (a d') hadj (hstem' d' (by omega)), hd]
    -- the codes: `g` parts from both `a` and `b` at `p`
    have hgcomp : rayCode g < rayCode b ↔ rayCode g < rayCode a := by
      rw [hcodes hg hb.adj sgb.1 sgb.2,
        hcodes hg ha.adj (fun i hi => (sag.1 i hi).symm) (Ne.symm sag.2), hqp,
        turnDigit_eq_of_agree sab.1 hpd']
    refine ((cyc_rotate _ _ _).trans (cyc_rotate _ _ _)).trans ((cyc_iff_lt_of hgcomp
      (hcodes_ne hg hb.adj sgb.1 sgb.2)
      (hcodes_ne hg ha.adj (fun i hi => (sag.1 i hi).symm) (Ne.symm sag.2))).trans
      ((hcodes hb.adj ha.adj (fun i hi => (sab.1 i hi).symm) (Ne.symm sab.2)).trans ?_))
    rw [hd', turnDigit_succ, turnDigit_succ, ← sab.1 (d' + 1) (by omega),
      ← sab.1 d' (by omega)]
    have hA := ha.adj (d' + 1)
    have hB : squareLattice.Adj (a (d' + 1)) (a d') := (ha.adj d').symm
    have hBn : squareLattice.Adj (a (d' + 1)) (b (d' + 1 + 1)) := by
      rw [sab.1 (d' + 1) (by omega)]; exact hb.adj (d' + 1)
    apply fin4_stem
    · exact dirIndex_ne_of hA hB (fun e => by have := ha.injective e; omega)
    · exact dirIndex_ne_of hA hBn (by have := sab.2; rw [hd'] at this; exact this)
    · exact dirIndex_ne_of hB hBn (fun e => by
        rw [sab.1 d' (by omega)] at e
        have := hb.injective e; omega)


end AhlbergHoffman.A2.PartC
