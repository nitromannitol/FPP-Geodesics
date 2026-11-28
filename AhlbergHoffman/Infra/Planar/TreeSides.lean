/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.TreeOrder

/-!
# Circular order of rays, sides of lines and end order

* `treeSBtw_iff_isRightOf`: for pairwise tree-like rays `a, g, b` from a common root, `g` is
  between `a` and `b` in the circular order exactly when its vertices off `a ∪ b` lie to the right
  of the line `lineOfRays a b`.
* `treeSBtw_iff_eventuallyBelow`: for three such rays going to `s = +∞`, the circular order is the
  cyclic end order.

Both rest on `treeSBtw_iff_of_turns`: for any side predicate which is constant along walks
avoiding an obstacle and follows the turns of the line in along `a` and out along `b`, the
circular order is that side. Its proof locates the vertex where `g` leaves `a ∪ b` and compares
the turn there with the digits of the codes.
-/

@[expose] public section

open Filter SimpleGraph

namespace AhlbergHoffman.Planar

theorem cyc_iff_lt_of {α : Type*} [LinearOrder α] {x y z : α} (h : z < x ↔ z < y)
    (hx : z ≠ x) (hy : z ≠ y) : Cyc x y z ↔ x < y := by
  unfold Cyc
  rcases lt_or_gt_of_ne hx with hzx | hxz
  · have hzy := h.1 hzx
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩)
      · exact absurd (h2.trans hzy) (lt_irrefl _)
      · exact absurd (h1.trans hzy) (lt_irrefl _)
      · exact h2
    · intro hxy; exact Or.inr (Or.inr ⟨hzx, hxy⟩)
  · have hyz : y < z := lt_of_le_of_ne (not_lt.1 fun h' => (not_lt.2 hxz.le) (h.2 h')) hy.symm
    constructor
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩)
      · exact h1
      · exact absurd (h2.trans hxz) (lt_irrefl _)
      · exact absurd (h1.trans hxz) (lt_irrefl _)
    · intro hxy; exact Or.inl ⟨hxy, hyz⟩

theorem cyc_rotate {α : Type*} [LinearOrder α] (x y z : α) : Cyc x y z ↔ Cyc y z x := by
  unfold Cyc; tauto

theorem fin4_arm (A G B : Fin 4) (h1 : A ≠ G) (h2 : A ≠ B) (h3 : G ≠ B) :
    A - B - 1 < G - B - 1 ↔ sbtw A G B := by
  revert A G B; simp only [Fin.sbtw_iff]; decide

theorem fin4_arm' (B G Bn : Fin 4) (h1 : B ≠ G) (h2 : B ≠ Bn) (h3 : G ≠ Bn) :
    G - B - 1 < Bn - B - 1 ↔ sbtw B G Bn := by
  revert B G Bn; simp only [Fin.sbtw_iff]; decide

theorem fin4_branch (A G Bn B : Fin 4) :
    Cyc (A - B - 1) (G - B - 1) (Bn - B - 1) ↔ sbtw A G Bn := by
  unfold Cyc; revert A G Bn B; simp only [Fin.sbtw_iff]; decide

theorem fin4_stem (A B Bn : Fin 4) (h1 : A ≠ B) (h2 : A ≠ Bn) (h3 : B ≠ Bn) :
    Bn - B - 1 < A - B - 1 ↔ sbtw A B Bn := by
  revert A B Bn; simp only [Fin.sbtw_iff]; decide

theorem turnDigit_succ (g : ℕ → ℤ × ℤ) (k : ℕ) :
    turnDigit g (k + 1) = dirIndex (g (k + 2) - g (k + 1)) - dirIndex (g k - g (k + 1)) - 1 := by
  simp [turnDigit]

theorem dirIndex_ne_of {x y y' : ℤ × ℤ} (h : squareLattice.Adj x y) (h' : squareLattice.Adj x y')
    (hne : y ≠ y') : dirIndex (y - x) ≠ dirIndex (y' - x) := fun e =>
  hne (eq_of_dirIndex_sub_eq h h' e)

theorem mem_range_lineOfRays {a b : ℕ → ℤ × ℤ} {z : ℤ × ℤ} (hz : z ∈ Set.range (lineOfRays a b)) :
    (∃ i, splitIndex a b ≤ i ∧ z = a i) ∨ (∃ i, splitIndex a b ≤ i ∧ z = b i) := by
  obtain ⟨n, rfl⟩ := hz
  unfold lineOfRays
  split_ifs
  · exact Or.inr ⟨_, by omega, rfl⟩
  · exact Or.inl ⟨_, by omega, rfl⟩

/-- Sides are unchanged along a walk avoiding the line. -/
theorem isRightOf_iff_of_walk {ℓ : ℤ → ℤ × ℤ} {u v : ℤ × ℤ} (p : squareLattice.Walk u v)
    (hp : ∀ x ∈ p.support, x ∉ Set.range ℓ) : IsRightOf ℓ u ↔ IsRightOf ℓ v :=
  ⟨fun h => h.of_walk p hp, fun h => h.of_walk p.reverse fun x hx => hp x (by
    rw [Walk.support_reverse, List.mem_reverse] at hx; exact hx)⟩

theorem isRightOf_iff_of_seq {ℓ : ℤ → ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : ∀ n, squareLattice.Adj (g n) (g (n + 1))) {i j : ℕ} (hij : i ≤ j)
    (hoff : ∀ k, i ≤ k → k ≤ j → g k ∉ Set.range ℓ) : IsRightOf ℓ (g i) ↔ IsRightOf ℓ (g j) := by
  refine isRightOf_iff_of_walk ((seqWalk g hg i (j - i)).copy rfl (by rw [Nat.add_sub_cancel' hij]))
    fun x hx => ?_
  rw [Walk.support_copy, mem_support_seqWalk_iff] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  exact hoff _ (by omega) (by omega)

/-- The circular order from a side predicate. Let `S` be a predicate on vertices which is
constant along walks avoiding a set `O`, and which near the tree of `a` and `b` follows the turn
of the line in along `a` and out along `b` (`hA`, `hB`, `hV`). Then `g` is between `a` and `b`
exactly when `S` holds at its vertices after it leaves `a ∪ b` (before it meets `O`). -/
theorem treeSBtw_iff_of_turns {a g b : ℕ → ℤ × ℤ} (ha : IsRay squareLattice a)
    (hg : IsRay squareLattice g) (hb : IsRay squareLattice b) (hga : g 0 = a 0) (hba : b 0 = a 0)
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
    {n : ℕ} (hnag : splitIndex a g < n) (hngb : splitIndex g b < n)
    (hgO : ∀ k, splitIndex a g < k → splitIndex g b < k → k ≤ n → g k ∉ O) :
    TreeSBtw a g b ↔ S (g n) := by
  have hseq : ∀ i j, i ≤ j → (∀ k, i ≤ k → k ≤ j → g k ∉ O) → (S (g i) ↔ S (g j)) := by
    intro i j hij hoff
    refine hwalk _ _ ((seqWalk g hg.adj i (j - i)).copy rfl (by rw [Nat.add_sub_cancel' hij]))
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
    have hadj : squareLattice.Adj w (g (p + 1)) := by rw [← hw]; exact hg.adj p
    rw [hA p (by rw [hd]; exact hdp) hpK (g (p + 1)) hadj hy1]
    -- the codes
    have hbg1 : ∀ i ≤ d, b i = g i := fun i hi => (sab.1 i hi).symm.trans (sag.1 i (by omega))
    have hbg2 : b (d + 1) ≠ g (d + 1) := fun e => sab.2 ((sag.1 (d + 1) (by omega)).trans e.symm)
    have hba1 : ∀ i ≤ d, b i = a i := fun i hi => (sab.1 i hi).symm
    have hbcomp : rayCode b < rayCode a ↔ rayCode b < rayCode g := by
      rw [hcodes (k := d) hb.adj ha.adj hba1 (Ne.symm sab.2),
        hcodes (k := d) hb.adj hg.adj hbg1 hbg2, turnDigit_eq_of_agree sag.1 hdp]
    refine (cyc_iff_lt_of hbcomp (hcodes_ne (k := d) hb.adj ha.adj hba1 (Ne.symm sab.2))
      (hcodes_ne (k := d) hb.adj hg.adj hbg1 hbg2)).trans
      ((hcodes ha.adj hg.adj sag.1 sag.2).trans ?_)
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [turnDigit_succ, turnDigit_succ, hw, ← sag.1 p' (by omega)]
    simp only [Nat.add_sub_cancel]
    have hA := ha.adj (p' + 1)
    have hB : squareLattice.Adj (a (p' + 1)) (a p') := (ha.adj p').symm
    have hG : squareLattice.Adj w (g (p' + 1 + 1)) := by rw [← hw]; exact hg.adj (p' + 1)
    apply fin4_arm
    · exact dirIndex_ne_of hA hG sag.2
    · exact dirIndex_ne_of hA hB (fun e => by have := ha.injective e; omega)
    · exact dirIndex_ne_of hG hB (fun e => by
        rw [show a p' = g p' from sag.1 p' (by omega)] at e
        have := hg.injective e; omega)
  · -- `p = d`
    rcases lt_or_ge d q with hdq | hqd''
    · -- case B: `g` leaves along the arm `b`, beyond the branch vertex
      set w := b q
      have hw : g q = w := sgb.1 q le_rfl
      have hy1 : g (q + 1) ∉ O := hoffg (q + 1) (by omega) (by omega) (by omega)
      have hyn : S (g (q + 1)) ↔ S (g n) :=
        hseq _ _ (by omega) fun k h1 h2 => hoffg k (by omega) (by omega) h2
      rw [← hyn]
      have hadj : squareLattice.Adj w (g (q + 1)) := by rw [← hw]; exact hg.adj q
      rw [hB q (by rw [hd]; exact hdq) hqK (g (q + 1)) hadj hy1]
      have hacomp : rayCode a < rayCode g ↔ rayCode a < rayCode b := by
        rw [hcodes ha.adj hg.adj sag.1 sag.2, hcodes ha.adj hb.adj sab.1 sab.2,
          turnDigit_eq_of_agree sgb.1 hdq]
      refine (cyc_rotate _ _ _).trans ((cyc_iff_lt_of hacomp
        (hcodes_ne ha.adj hg.adj sag.1 sag.2) (hcodes_ne ha.adj hb.adj sab.1 sab.2)).trans
        ((hcodes hg.adj hb.adj sgb.1 sgb.2).trans ?_))
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      rw [turnDigit_succ, turnDigit_succ, hw, sgb.1 q' (by omega)]
      simp only [Nat.add_sub_cancel]
      have hBn := hb.adj (q' + 1)
      have hB : squareLattice.Adj (b (q' + 1)) (b q') := (hb.adj q').symm
      have hG : squareLattice.Adj w (g (q' + 1 + 1)) := by rw [← hw]; exact hg.adj (q' + 1)
      apply fin4_arm'
      · exact dirIndex_ne_of hB hG (fun e => by
          rw [← sgb.1 q' (by omega)] at e
          have := hg.injective e; omega)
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
        rw [hd, ← hgv]; exact hg.adj d
      rw [hV (g (d + 1)) hadj hy1, hd]
      have hag2 := hcodes ha.adj hg.adj sag.1 sag.2
      have hgb2 := hcodes (k := d) hg.adj hb.adj (fun i hi => sgb.1 i (by omega))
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
        rw [sag.1 p le_rfl]; exact (hg.adj p).symm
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
      rw [hcodes hg.adj hb.adj sgb.1 sgb.2,
        hcodes hg.adj ha.adj (fun i hi => (sag.1 i hi).symm) (Ne.symm sag.2), hqp,
        turnDigit_eq_of_agree sab.1 hpd']
    refine ((cyc_rotate _ _ _).trans (cyc_rotate _ _ _)).trans ((cyc_iff_lt_of hgcomp
      (hcodes_ne hg.adj hb.adj sgb.1 sgb.2)
      (hcodes_ne hg.adj ha.adj (fun i hi => (sag.1 i hi).symm) (Ne.symm sag.2))).trans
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

/-- Circular order and sides: `g` is between `a` and `b` exactly when its vertices off `a ∪ b`
lie to the right of the line formed by `a` and `b`. -/
theorem treeSBtw_iff_isRightOf {a g b : ℕ → ℤ × ℤ} (ha : IsRay squareLattice a)
    (hg : IsRay squareLattice g) (hb : IsRay squareLattice b) (hga : g 0 = a 0) (hba : b 0 = a 0)
    (hag : TreeLike a g) (hgb : TreeLike g b) (hab : TreeLike a b) (hne : a ≠ b)
    (hp : ColumnFinite (lineOfRays a b)) {n : ℕ} (hn : g n ∉ Set.range a ∪ Set.range b) :
    TreeSBtw a g b ↔ IsRightOf (lineOfRays a b) (g n) := by
  have hL := isLine_lineOfRays ha hb hba.symm hab hne
  have hna : g n ∉ Set.range a := fun h => hn (Or.inl h)
  have hnb : g n ∉ Set.range b := fun h => hn (Or.inr h)
  have hag' : a ≠ g := fun e => hna ⟨n, by rw [e]⟩
  have hgb' : g ≠ b := fun e => hnb ⟨n, by rw [e]⟩
  have sag := splitIndex_spec hga.symm hag'
  have sgb := splitIndex_spec (hga.trans hba.symm) hgb'
  have hneg : ∀ m : ℕ, lineOfRays a b (-(m : ℤ)) = a (splitIndex a b + m) :=
    lineOfRays_neg' hba.symm hne
  have hpos : ∀ m : ℕ, lineOfRays a b (m : ℤ) = b (splitIndex a b + m) := lineOfRays_natCast a b
  have hnag : splitIndex a g < n := by
    by_contra h; simp only [not_lt] at h; exact hna ⟨n, sag.1 n h⟩
  have hngb : splitIndex g b < n := by
    by_contra h; simp only [not_lt] at h; exact hnb ⟨n, (sgb.1 n h).symm⟩
  refine treeSBtw_iff_of_turns ha hg hb hga hba hne hag' hgb'
    (IsRightOf (lineOfRays a b)) (Set.range (lineOfRays a b))
    (fun u v p hp => isRightOf_iff_of_walk p hp) (K := n) ?_ ?_ ?_ ?_ hnag.le hngb.le hnag hngb ?_
  · intro k hk _ y hy hyO
    have e0 : lineOfRays a b (-((k - splitIndex a b : ℕ) : ℤ)) = a k := by
      rw [hneg]; congr 1; omega
    have e1 : lineOfRays a b (-((k - splitIndex a b : ℕ) : ℤ) - 1) = a (k + 1) := by
      rw [show -((k - splitIndex a b : ℕ) : ℤ) - 1 = -((k - splitIndex a b + 1 : ℕ) : ℤ) by
        push_cast; ring, hneg]; congr 1; omega
    have e2 : lineOfRays a b (-((k - splitIndex a b : ℕ) : ℤ) + 1) = a (k - 1) := by
      rw [show -((k - splitIndex a b : ℕ) : ℤ) + 1 = -((k - splitIndex a b - 1 : ℕ) : ℤ) by
        omega, hneg]; congr 1; omega
    rw [← e0] at hy
    rw [isRightOf_iff hL hp hy hyO, e0, e1, e2]
  · intro k hk _ y hy hyO
    have e0 : lineOfRays a b ((k - splitIndex a b : ℕ) : ℤ) = b k := by
      rw [hpos]; congr 1; omega
    have e1 : lineOfRays a b (((k - splitIndex a b : ℕ) : ℤ) - 1) = b (k - 1) := by
      rw [show ((k - splitIndex a b : ℕ) : ℤ) - 1 = ((k - splitIndex a b - 1 : ℕ) : ℤ) by omega,
        hpos]; congr 1; omega
    have e2 : lineOfRays a b (((k - splitIndex a b : ℕ) : ℤ) + 1) = b (k + 1) := by
      rw [show ((k - splitIndex a b : ℕ) : ℤ) + 1 = ((k - splitIndex a b + 1 : ℕ) : ℤ) by
        push_cast; ring, hpos]; congr 1; omega
    rw [← e0] at hy
    rw [isRightOf_iff hL hp hy hyO, e0, e1, e2]
  · intro y hy hyO
    have e0 : lineOfRays a b 0 = a (splitIndex a b) := by
      have := hneg 0; simpa using this
    have e1 : lineOfRays a b (0 - 1) = a (splitIndex a b + 1) := by
      have := hneg 1; simpa using this
    have e2 : lineOfRays a b (0 + 1) = b (splitIndex a b + 1) := by
      have := hpos 1; simpa using this
    rw [← e0] at hy
    rw [isRightOf_iff hL hp hy hyO, e0, e1, e2]
  · intro k hk hmem
    rcases mem_range_lineOfRays hmem with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
    · have := ha.injective e; omega
    · have := (hab k i e).1; omega
  · intro k h1 h2 _ hk
    rcases mem_range_lineOfRays hk with ⟨i, -, e⟩ | ⟨i, -, e⟩
    · exact hag.ne_of_lt_right hga.symm hag' (i := i) h1 e.symm
    · exact hgb.ne_of_lt_left (hga.trans hba.symm) hgb' (j := i) h2 e

/-! ### Circular order and end order -/

theorem eventuallyBelow_total_of_treeLike {x y : ℕ → ℤ × ℤ} (hx : IsRay squareLattice x)
    (hy : IsRay squareLattice y) (h0 : x 0 = y 0) (ht : TreeLike x y) (hne : x ≠ y)
    (hxs : Tendsto (fun n => (x n).1) atTop atTop) (hys : Tendsto (fun n => (y n).1) atTop atTop) :
    EventuallyBelow x y ∨ EventuallyBelow y x :=
  eventuallyBelow_or_eventuallyBelow hx.adj hy.adj hxs hys
    ⟨splitIndex x y + 1, fun i j hi _ => ht.ne_of_lt_left h0 hne (by omega)⟩

/-- Circular order and end order, for rays going to `s = +∞`. -/
theorem treeSBtw_iff_eventuallyBelow {g₁ g₂ g₃ : ℕ → ℤ × ℤ} (h₁ : IsRay squareLattice g₁)
    (h₂ : IsRay squareLattice g₂) (h₃ : IsRay squareLattice g₃) (h₂₀ : g₂ 0 = g₁ 0)
    (h₃₀ : g₃ 0 = g₁ 0) (h₁₂ : TreeLike g₁ g₂) (h₂₃ : TreeLike g₂ g₃) (h₁₃ : TreeLike g₁ g₃)
    (hne₁₂ : g₁ ≠ g₂) (hne₂₃ : g₂ ≠ g₃) (hne₁₃ : g₁ ≠ g₃)
    (hs₁ : Tendsto (fun n => (g₁ n).1) atTop atTop) (hs₂ : Tendsto (fun n => (g₂ n).1) atTop atTop)
    (hs₃ : Tendsto (fun n => (g₃ n).1) atTop atTop) :
    TreeSBtw g₁ g₂ g₃ ↔
      EventuallyBelow g₁ g₂ ∧ EventuallyBelow g₂ g₃ ∨
        EventuallyBelow g₂ g₃ ∧ EventuallyBelow g₃ g₁ ∨
        EventuallyBelow g₃ g₁ ∧ EventuallyBelow g₁ g₂ := by
  set ℓ := lineOfRays g₁ g₃ with hℓ
  have h13 : g₁ 0 = g₃ 0 := h₃₀.symm
  have hL : IsLine squareLattice ℓ := isLine_lineOfRays h₁ h₃ h13 h₁₃ hne₁₃
  set d := splitIndex g₁ g₃ with hd
  have hback : ∀ k : ℕ, ℓ (-(k : ℤ)) = g₁ (d + k) := fun k => lineOfRays_neg' h13 hne₁₃ k
  have hfwd : ∀ k : ℕ, ℓ (k : ℤ) = g₃ (d + k) := fun k => lineOfRays_natCast _ _ k
  have hshift : Tendsto (fun k : ℕ => d + k) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => by omega⟩
  have hlo : Tendsto (fun k : ℕ => (ℓ (-(k : ℤ))).1) atTop atTop := by
    simp only [hback]; exact hs₁.comp hshift
  have hhi : Tendsto (fun k : ℕ => (ℓ (k : ℤ)).1) atTop atTop := by
    simp only [hfwd]; exact hs₃.comp hshift
  have hc := columnFinite_of_tendsto hlo hhi
  have hbadj : ∀ n : ℕ, squareLattice.Adj (ℓ (-(n : ℤ))) (ℓ (-((n + 1 : ℕ) : ℤ))) := fun n => by
    rw [hback, hback, ← add_assoc]; exact h₁.adj _
  have hfadj : ∀ n : ℕ, squareLattice.Adj (ℓ (n : ℤ)) (ℓ ((n + 1 : ℕ) : ℤ)) := fun n => by
    rw [hfwd, hfwd, ← add_assoc]; exact h₃.adj _
  have ebl : ∀ h : ℕ → ℤ × ℤ, EventuallyBelow (fun n : ℕ => ℓ (-(n : ℤ))) h ↔
      EventuallyBelow g₁ h := fun h =>
    eventuallyBelow_congr_left hbadj hlo ⟨0, d, fun n => by simp [hback]⟩
  have ebr : ∀ h : ℕ → ℤ × ℤ, EventuallyBelow h (fun n : ℕ => ℓ (n : ℤ)) ↔
      EventuallyBelow h g₃ := fun h =>
    eventuallyBelow_congr_right hfadj hhi ⟨0, d, fun n => by simp [hfwd]⟩
  have ebl' : ∀ h : ℕ → ℤ × ℤ, EventuallyBelow h (fun n : ℕ => ℓ (-(n : ℤ))) ↔
      EventuallyBelow h g₁ := fun h =>
    eventuallyBelow_congr_right hbadj hlo ⟨0, d, fun n => by simp [hback]⟩
  have ebr' : ∀ h : ℕ → ℤ × ℤ, EventuallyBelow (fun n : ℕ => ℓ (n : ℤ)) h ↔
      EventuallyBelow g₃ h := fun h =>
    eventuallyBelow_congr_left hfadj hhi ⟨0, d, fun n => by simp [hfwd]⟩
  -- `g₂` leaves `g₁ ∪ g₃` and stays off the line
  set m := max (splitIndex g₂ g₁) (splitIndex g₂ g₃) with hm
  have hoff : ∀ n, m < n → g₂ n ∉ Set.range g₁ ∪ Set.range g₃ := by
    intro n hn hmem
    rcases hmem with ⟨i, hi⟩ | ⟨i, hi⟩
    · have e := splitIndex_comm h₂₀ hne₁₂.symm
      exact h₁₂.ne_of_lt_right h₂₀.symm hne₁₂ (i := i) (j := n) (by rw [e]; omega) hi
    · exact h₂₃.ne_of_lt_left (h₂₀.trans h₃₀.symm) hne₂₃ (i := n) (j := i) (by omega) hi.symm
  have hoffℓ : ∀ᶠ n in atTop, g₂ n ∉ Set.range ℓ := by
    filter_upwards [eventually_gt_atTop m] with n hn
    exact fun h => hoff n hn (range_lineOfRays_subset _ _ h)
  -- the circular order is the side of `g₂`
  have hT3 : TreeSBtw g₁ g₂ g₃ ↔ ∀ᶠ n in atTop, IsRightOf ℓ (g₂ n) := by
    constructor
    · intro h
      filter_upwards [eventually_gt_atTop m] with n hn
      exact (treeSBtw_iff_isRightOf h₁ h₂ h₃ h₂₀ h₃₀ h₁₂ h₂₃ h₁₃ hne₁₃ hc (hoff n hn)).1 h
    · intro h
      obtain ⟨n, hn1, hn2⟩ := (h.and (eventually_gt_atTop m)).exists
      exact (treeSBtw_iff_isRightOf h₁ h₂ h₃ h₂₀ h₃₀ h₁₂ h₂₃ h₁₃ hne₁₃ hc (hoff n hn2)).2 hn1
  -- totality and asymmetry of the end order between the three rays
  have t12 := eventuallyBelow_total_of_treeLike h₁ h₂ h₂₀.symm h₁₂ hne₁₂ hs₁ hs₂
  have t23 := eventuallyBelow_total_of_treeLike h₂ h₃ (h₂₀.trans h₃₀.symm) h₂₃ hne₂₃ hs₂ hs₃
  have t13 := eventuallyBelow_total_of_treeLike h₁ h₃ h13 h₁₃ hne₁₃ hs₁ hs₃
  have a12 := not_eventuallyBelow_and g₁ g₂
  have a23 := not_eventuallyBelow_and g₂ g₃
  have a13 := not_eventuallyBelow_and g₁ g₃
  rw [hT3]
  rcases t13 with h13' | h31'
  · -- the backward end of the line is below its forward end
    have hord : EventuallyBelow (fun n : ℕ => ℓ (-(n : ℤ))) (fun n : ℕ => ℓ (n : ℤ)) :=
      (ebl _).2 ((ebr _).2 h13')
    rw [eventually_isRightOf_iff hL hlo hhi hord h₂.adj hs₂ hoffℓ, ebl, ebr]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd ⟨h13', h⟩ a13
      · exact absurd ⟨h13', h⟩ a13
  · -- reverse the line
    set ℓr : ℤ → ℤ × ℤ := fun n => ℓ (-n) with hℓr
    have hLr : IsLine squareLattice ℓr :=
      ⟨fun n => by
        have := hL.adj (-n - 1)
        simp only [hℓr, show -n - 1 + 1 = -n by ring] at this ⊢
        rw [show -(n + 1) = -n - 1 by ring]; exact this.symm,
       fun x y h => by have := hL.injective h; omega⟩
    have hlor : Tendsto (fun k : ℕ => (ℓr (-(k : ℤ))).1) atTop atTop := by
      simp only [hℓr, neg_neg]; exact hhi
    have hhir : Tendsto (fun k : ℕ => (ℓr (k : ℤ)).1) atTop atTop := by
      simp only [hℓr]; exact hlo
    have hcr := columnFinite_of_tendsto hlor hhir
    have hordr : EventuallyBelow (fun n : ℕ => ℓr (-(n : ℤ))) (fun n : ℕ => ℓr (n : ℤ)) := by
      simp only [hℓr, neg_neg]; exact (ebr' _).2 ((ebl' _).2 h31')
    have hoffr : ∀ᶠ n in atTop, g₂ n ∉ Set.range ℓr := by
      filter_upwards [hoffℓ] with n hn
      rwa [hℓr, range_comp_neg]
    have hEO := eventually_isRightOf_iff hLr hlor hhir hordr h₂.adj hs₂ hoffr
    simp only [hℓr, neg_neg] at hEO
    rw [ebr', ebl'] at hEO
    have hside : (∀ᶠ n in atTop, IsRightOf ℓ (g₂ n)) ↔ ¬ ∀ᶠ n in atTop, IsRightOf ℓr (g₂ n) := by
      have hleft : ∀ x, IsRightOf ℓ x ↔ IsLeftOf ℓr x := fun x => isLeftOf_neg_iff.symm
      simp only [hleft]
      constructor
      · intro hl hr
        obtain ⟨n, hn1, hn2⟩ := (hl.and hr).exists
        exact not_isLeftOf_and_isRightOf hLr hcr _ ⟨hn1, hn2⟩
      · intro hnr
        rcases eventually_isLeftOf_or_eventually_isRightOf hLr h₂.adj hoffr with h | h
        · exact h
        · exact absurd h hnr
    rw [hside]
    simp only [hℓr] at hEO ⊢
    rw [hEO]
    constructor
    · intro hn
      rcases t23 with h23 | h32
      · exact Or.inr (Or.inl ⟨h23, h31'⟩)
      · rcases t12 with h12 | h21
        · exact Or.inr (Or.inr ⟨h31', h12⟩)
        · exact absurd ⟨h32, h21⟩ hn
    · rintro (⟨h12, h23⟩ | ⟨h23, -⟩ | ⟨-, h12⟩) ⟨h32, h21⟩
      · have := (h12.trans h23).trans h31'
        exact not_eventuallyBelow_and g₁ g₁ ⟨this, this⟩
      · exact a23 ⟨h23, h32⟩
      · exact a12 ⟨h12, h21⟩

end AhlbergHoffman.Planar
