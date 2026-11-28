/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.LinkChargeAuxMain

/-!
# Helpers for the link charge (B2-link-charge): the four labels of a pair

The rays of the cell `c` are labeled `(c, b, s)` with `b` the sign (`true` for the backward
arms) and `s` the member of the pair (`true` for the primed one). The slope intervals of different
cells are disjoint and the two slopes of a cell are distinct, so the angular keys are injective
and no label lies between the two members of a pair of the same sign.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.EndBoundary

/-- **The link charge bound, with a general index of cells.** -/
theorem linkCharge_labels_le (ω : Config) (hω : IsMetricConfig ω) (n : ℤ × ℤ) (hn : n ≠ 0)
    (σ : Plane → ℝ) (hσ : ∀ w, σ w = inner ℝ (toPlane (-n.2, n.1)) w / inner ℝ (toPlane n) w)
    {ι : Type} [Fintype ι] (gf gf' gb gb' : ι → ℕ → ℤ × ℤ)
    (Bf Bf' Bb Bb' : ι → ℤ × ℤ → ℤ × ℤ → ℝ) (u u' : ι → Plane)
    (hgf : ∀ c, gf c ∈ rays ω (gf c 0)) (hgf' : ∀ c, gf' c ∈ rays ω (gf' c 0))
    (hgb : ∀ c, gb c ∈ rays ω (gb c 0)) (hgb' : ∀ c, gb' c ∈ rays ω (gb' c 0))
    (hBf : ∀ c, IsBusemann ω (gf c) (Bf c)) (hBf' : ∀ c, IsBusemann ω (gf' c) (Bf' c))
    (hBb : ∀ c, IsBusemann ω (gb c) (Bb c)) (hBb' : ∀ c, IsBusemann ω (gb' c) (Bb' c))
    (hdf : ∀ c, dir (gf c) = {u c}) (hdf' : ∀ c, dir (gf' c) = {u' c})
    (hdb : ∀ c, dir (gb c) = {-(u c)}) (hdb' : ∀ c, dir (gb' c) = {-(u' c)})
    (hpos : ∀ c, 0 < inner ℝ (toPlane n) (u c) ∧ 0 < inner ℝ (toPlane n) (u' c))
    (lo hi : ι → ℝ)
    (hin : ∀ c, lo c ≤ σ (u c) ∧ σ (u c) ≤ hi c ∧ lo c ≤ σ (u' c) ∧ σ (u' c) ≤ hi c)
    (hne : ∀ c, σ (u c) ≠ σ (u' c)) (hdisj : ∀ c c', c ≠ c' → hi c < lo c' ∨ hi c' < lo c)
    (x y : ℤ × ℤ) :
    ∑ c, (|Bf' c x y - Bf c x y| + |Bb' c x y - Bb c x y|) ≤ 4 * (passageTime ω x y : ℝ) := by
  classical
  have hbool : ∀ s s' t : Bool, s ≠ s' → t = s ∨ t = s' := by decide
  obtain ⟨v, hv⟩ : ∃ v : ι × Bool × Bool → Plane,
      ∀ l, v l = if l.2.2 then u' l.1 else u l.1 := ⟨_, fun _ => rfl⟩
  obtain ⟨key, hkey⟩ : ∃ key : ι × Bool × Bool → ℝ,
      ∀ l, key l = linkChargeAng n l.2.1 (v l) := ⟨_, fun _ => rfl⟩
  have hvpos : ∀ l, 0 < inner ℝ (toPlane n) (v l) := by
    rintro ⟨c, b, s⟩
    cases s
    · simpa [hv] using (hpos c).1
    · simpa [hv] using (hpos c).2
  have hre : ∀ l, 0 < (linkChargeRot n (v l)).re := fun l => by
    rw [linkChargeRot_re]
    exact hvpos l
  have hslope : ∀ l, (linkChargeRot n (v l)).im / (linkChargeRot n (v l)).re = σ (v l) := fun l => by
    rw [linkChargeRot_im, linkChargeRot_re, hσ]
  have hvin : ∀ l, lo l.1 ≤ σ (v l) ∧ σ (v l) ≤ hi l.1 := by
    rintro ⟨c, b, s⟩
    cases s
    · simpa [hv] using ⟨(hin c).1, (hin c).2.1⟩
    · simpa [hv] using ⟨(hin c).2.2.1, (hin c).2.2.2⟩
  -- equal slopes force equal cell and equal member
  have hslope_inj : ∀ l₁ l₂ : ι × Bool × Bool, σ (v l₁) = σ (v l₂) →
      l₁.1 = l₂.1 ∧ l₁.2.2 = l₂.2.2 := by
    intro l₁ l₂ heq
    have hc : l₁.1 = l₂.1 := by
      by_contra hcc
      rcases hdisj _ _ hcc with h | h
      · linarith [(hvin l₁).2, (hvin l₂).1]
      · linarith [(hvin l₂).2, (hvin l₁).1]
    refine ⟨hc, ?_⟩
    obtain ⟨c, b, s⟩ := l₁
    obtain ⟨c', b', s'⟩ := l₂
    simp only at hc
    subst hc
    cases s <;> cases s' <;> simp only [hv] at heq ⊢ <;> simp at heq ⊢
    · exact hne c heq
    · exact hne c heq.symm
  have hkF : ∀ l : ι × Bool × Bool, l.2.1 = false →
      -(Real.pi / 2) < key l ∧ key l < Real.pi / 2 := by
    intro l hl
    rw [hkey, hl]
    exact linkChargeAng_false_mem (hre l)
  have hkT : ∀ l : ι × Bool × Bool, l.2.1 = true →
      Real.pi / 2 < key l ∧ key l < 3 * Real.pi / 2 := by
    intro l hl
    rw [hkey, hl]
    exact linkChargeAng_true_mem (hre l)
  have hkey_lt : ∀ l₁ l₂ : ι × Bool × Bool, l₁.2.1 = l₂.2.1 →
      (key l₁ < key l₂ ↔ σ (v l₁) < σ (v l₂)) := by
    intro l₁ l₂ hl
    rw [hkey, hkey, hl, linkChargeAng_lt_iff _ (hre l₁) (hre l₂), hslope, hslope]
  have hinj : Function.Injective key := by
    intro l₁ l₂ h
    have hb : l₁.2.1 = l₂.2.1 := by
      obtain ⟨c, b, s⟩ := l₁
      obtain ⟨c', b', s'⟩ := l₂
      cases b <;> cases b'
      · rfl
      · have h1 := hkF (c, false, s) rfl
        have h2 := hkT (c', true, s') rfl
        linarith [h1.2, h2.1]
      · have h1 := hkT (c, true, s) rfl
        have h2 := hkF (c', false, s') rfl
        linarith [h1.1, h2.2]
      · rfl
    have hσeq : σ (v l₁) = σ (v l₂) := by
      apply le_antisymm
      · exact not_lt.mp fun hlt => by
          have := (hkey_lt l₂ l₁ hb.symm).mpr hlt
          linarith
      · exact not_lt.mp fun hlt => by
          have := (hkey_lt l₁ l₂ hb).mpr hlt
          linarith
    obtain ⟨h1, h2⟩ := hslope_inj l₁ l₂ hσeq
    exact Prod.ext h1 (Prod.ext hb h2)
  -- no label between the two members of a pair
  have hbet0 : ∀ (c : ι) (b s s' : Bool) (d : ι × Bool × Bool), s ≠ s' →
      key (c, b, s) < key d → key d < key (c, b, s') → False := by
    intro c b s s' d hss h1 h2
    have hbd : d.2.1 = b := by
      cases b <;> cases hd' : d.2.1
      · rfl
      · have := hkF (c, false, s') rfl
        have := hkT d hd'
        linarith
      · have := hkT (c, true, s) rfl
        have := hkF d hd'
        linarith
      · rfl
    have hlow := (hkey_lt (c, b, s) d hbd.symm).mp h1
    have hhigh := (hkey_lt d (c, b, s') hbd).mp h2
    have hc : d.1 = c := by
      by_contra hcc
      rcases hdisj _ _ hcc with h | h
      · linarith [(hvin d).2, (hvin (c, b, s)).1]
      · linarith [(hvin d).1, (hvin (c, b, s')).2]
    have hs : d.2.2 = s ∨ d.2.2 = s' := by
      exact hbool s s' d.2.2 hss
    have hd_eq : d = (c, b, d.2.2) := Prod.ext hc (Prod.ext hbd rfl)
    rcases hs with hs | hs
    · rw [hd_eq, hs] at h1
      exact lt_irrefl _ h1
    · rw [hd_eq, hs] at h2
      exact lt_irrefl _ h2
  have hbet : ∀ (p : ι × Bool) (d : ι × Bool × Bool),
      ¬ (key (p.1, p.2, false) < key d ∧ key d < key (p.1, p.2, true)) ∧
      ¬ (key (p.1, p.2, true) < key d ∧ key d < key (p.1, p.2, false)) := by
    intro p d
    exact ⟨fun h => hbet0 p.1 p.2 false true d (by simp) h.1 h.2,
      fun h => hbet0 p.1 p.2 true false d (by simp) h.1 h.2⟩
  have hsep : ∀ p q : ι × Bool, p ≠ q →
      (p.1, p.2, false) ≠ (q.1, q.2, false) ∧ (p.1, p.2, false) ≠ (q.1, q.2, true) ∧
      (p.1, p.2, true) ≠ (q.1, q.2, false) ∧ (p.1, p.2, true) ≠ (q.1, q.2, true) := by
    rintro ⟨c, b⟩ ⟨c', b'⟩ hpq
    simp only [ne_eq, Prod.mk.injEq] at hpq ⊢
    tauto
  have hmain := linkCharge_labeled_le ω hω n hn
    (g := fun l => if l.2.1 then (if l.2.2 then gb' l.1 else gb l.1)
      else (if l.2.2 then gf' l.1 else gf l.1))
    (B := fun l => if l.2.1 then (if l.2.2 then Bb' l.1 else Bb l.1)
      else (if l.2.2 then Bf' l.1 else Bf l.1))
    v (fun l => l.2.1) key hkey
    (by rintro ⟨c, b, s⟩; cases b <;> cases s <;> simp [hgf, hgf', hgb, hgb'])
    (by rintro ⟨c, b, s⟩; cases b <;> cases s <;> simp [hBf, hBf', hBb, hBb'])
    (by
      rintro ⟨c, b, s⟩
      cases b <;> cases s <;> simp [linkChargeDir, hv, hdf, hdf', hdb, hdb'])
    hre hinj (fun p : ι × Bool => (p.1, p.2, false)) (fun p : ι × Bool => (p.1, p.2, true))
    (by simp) hbet hsep x y
  refine le_trans (le_of_eq ?_) hmain
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_bool]
  simp only [ite_true, ite_false, Bool.false_eq_true]
  exact add_comm _ _

end AhlbergHoffman.A2.EndBoundary
