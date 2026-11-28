/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.TreeOrder

/-!
# Selector helpers 2: weak circular order of digit sequences is prefix-closed (topic `Selector`, P2-13)

For sequences `x y z : ℕ → Fin 4` (the digits of ray codes), the weak circular order
`W x y z := (x ≤ y ≤ z) ∨ (y ≤ z ≤ x) ∨ (z ≤ x ≤ y)` in the lexicographic order holds iff its truncation to
the first `k + 1` digits holds for every `k`.
-/

@[expose] public section

open Filter

namespace AhlbergHoffman.Bigeo.Part2

/-- Lexicographic `x ≤ y` on the first `k + 1` digits. -/
def LexLEk (k : ℕ) (x y : ℕ → Fin 4) : Prop :=
  (∀ i ≤ k, x i = y i) ∨ ∃ n ≤ k, (∀ m < n, x m = y m) ∧ x n < y n

theorem LexLEk.mono {k l : ℕ} (hkl : k ≤ l) {x y : ℕ → Fin 4} (h : LexLEk l x y) : LexLEk k x y := by
  rcases h with h | ⟨n, hn, h1, h2⟩
  · exact Or.inl fun i hi => h i (hi.trans hkl)
  · by_cases hnk : n ≤ k
    · exact Or.inr ⟨n, hnk, h1, h2⟩
    · exact Or.inl fun i hi => h1 i (by omega)

theorem LexLEk.congr {k : ℕ} {x x' y y' : ℕ → Fin 4} (hx : ∀ i ≤ k, x i = x' i)
    (hy : ∀ i ≤ k, y i = y' i) : LexLEk k x y ↔ LexLEk k x' y' := by
  unfold LexLEk
  constructor
  · rintro (h | ⟨n, hn, h1, h2⟩)
    · exact Or.inl fun i hi => by rw [← hx i hi, ← hy i hi]; exact h i hi
    · refine Or.inr ⟨n, hn, fun m hm => ?_, ?_⟩
      · rw [← hx m (by omega), ← hy m (by omega)]; exact h1 m hm
      · rw [← hx n hn, ← hy n hn]; exact h2
  · rintro (h | ⟨n, hn, h1, h2⟩)
    · exact Or.inl fun i hi => by rw [hx i hi, hy i hi]; exact h i hi
    · refine Or.inr ⟨n, hn, fun m hm => ?_, ?_⟩
      · rw [hx m (by omega), hy m (by omega)]; exact h1 m hm
      · rw [hx n hn, hy n hn]; exact h2

theorem toLex_le_iff_forall (x y : ℕ → Fin 4) :
    toLex x ≤ toLex y ↔ ∀ k, LexLEk k x y := by
  constructor
  · intro h k
    rcases h.lt_or_eq with hlt | heq
    · obtain ⟨n, h1, h2⟩ := (Planar.toLex_lt_iff x y).1 hlt
      by_cases hnk : n ≤ k
      · exact Or.inr ⟨n, hnk, h1, h2⟩
      · exact Or.inl fun i hi => h1 i (by omega)
    · exact Or.inl fun i _ => by rw [toLex.injective heq]
  · intro h
    by_cases hxy : x = y
    · rw [hxy]
    · obtain ⟨n, hn⟩ : ∃ n, x n ≠ y n := by
        by_contra hc; push Not at hc; exact hxy (funext hc)
      classical
      let n0 := Nat.find (⟨n, hn⟩ : ∃ n, x n ≠ y n)
      have h0 : x n0 ≠ y n0 := Nat.find_spec (⟨n, hn⟩ : ∃ n, x n ≠ y n)
      have hm : ∀ m < n0, x m = y m := fun m hm => by
        by_contra hc; exact Nat.find_min (⟨n, hn⟩ : ∃ n, x n ≠ y n) hm hc
      rcases h n0 with h1 | ⟨n', hn', h1, h2⟩
      · exact absurd (h1 n0 le_rfl) h0
      · have : n' = n0 := by
          rcases lt_trichotomy n' n0 with hl | he | hg
          · exact absurd (hm n' hl) (ne_of_lt h2)
          · exact he
          · exact absurd (h1 n0 hg) h0
        rw [this] at h1 h2
        exact le_of_lt ((Planar.toLex_lt_iff x y).2 ⟨n0, h1, h2⟩)

/-- The weak circular order. -/
def WCyc (x y z : ℕ → Fin 4) : Prop :=
  (toLex x ≤ toLex y ∧ toLex y ≤ toLex z) ∨ (toLex y ≤ toLex z ∧ toLex z ≤ toLex x) ∨
    (toLex z ≤ toLex x ∧ toLex x ≤ toLex y)

/-- Its truncation. -/
def WCycK (k : ℕ) (x y z : ℕ → Fin 4) : Prop :=
  (LexLEk k x y ∧ LexLEk k y z) ∨ (LexLEk k y z ∧ LexLEk k z x) ∨ (LexLEk k z x ∧ LexLEk k x y)

theorem WCycK.mono {k l : ℕ} (hkl : k ≤ l) {x y z : ℕ → Fin 4} (h : WCycK l x y z) :
    WCycK k x y z := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a.mono hkl, b.mono hkl⟩
  · exact Or.inr (Or.inl ⟨a.mono hkl, b.mono hkl⟩)
  · exact Or.inr (Or.inr ⟨a.mono hkl, b.mono hkl⟩)

theorem WCycK.congr {k : ℕ} {x x' y y' z z' : ℕ → Fin 4} (hx : ∀ i ≤ k, x i = x' i)
    (hy : ∀ i ≤ k, y i = y' i) (hz : ∀ i ≤ k, z i = z' i) : WCycK k x y z ↔ WCycK k x' y' z' := by
  unfold WCycK
  rw [LexLEk.congr hx hy, LexLEk.congr hy hz, LexLEk.congr hz hx]

theorem wCyc_iff_forall (x y z : ℕ → Fin 4) : WCyc x y z ↔ ∀ k, WCycK k x y z := by
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) k
    · exact Or.inl ⟨(toLex_le_iff_forall _ _).1 a k, (toLex_le_iff_forall _ _).1 b k⟩
    · exact Or.inr (Or.inl ⟨(toLex_le_iff_forall _ _).1 a k, (toLex_le_iff_forall _ _).1 b k⟩)
    · exact Or.inr (Or.inr ⟨(toLex_le_iff_forall _ _).1 a k, (toLex_le_iff_forall _ _).1 b k⟩)
  · intro h
    by_contra hc
    have hA : ¬ ∀ k, LexLEk k x y ∧ LexLEk k y z := fun H => hc (Or.inl
      ⟨(toLex_le_iff_forall _ _).2 fun k => (H k).1, (toLex_le_iff_forall _ _).2 fun k => (H k).2⟩)
    have hB : ¬ ∀ k, LexLEk k y z ∧ LexLEk k z x := fun H => hc (Or.inr (Or.inl
      ⟨(toLex_le_iff_forall _ _).2 fun k => (H k).1, (toLex_le_iff_forall _ _).2 fun k => (H k).2⟩))
    have hC : ¬ ∀ k, LexLEk k z x ∧ LexLEk k x y := fun H => hc (Or.inr (Or.inr
      ⟨(toLex_le_iff_forall _ _).2 fun k => (H k).1, (toLex_le_iff_forall _ _).2 fun k => (H k).2⟩))
    push Not at hA hB hC
    obtain ⟨kA, hkA⟩ := hA
    obtain ⟨kB, hkB⟩ := hB
    obtain ⟨kC, hkC⟩ := hC
    have := (h (max kA (max kB kC)))
    rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact hkA (a.mono (le_max_left _ _)) (b.mono (le_max_left _ _))
    · exact hkB (a.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
        (b.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
    · exact hkC (a.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
        (b.mono (le_trans (le_max_right _ _) (le_max_right _ _)))

end AhlbergHoffman.Bigeo.Part2
