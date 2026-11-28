/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.LineWinding
import Mathlib.Data.Int.Interval

/-! # Replacing a finite segment of a lattice line by a simple path -/

@[expose] public section

open SimpleGraph Set

namespace AhlbergHoffman.Ordinary.ChordSeparation

variable {ℓ : ℤ → ℤ × ℤ} {m m' : ℤ}

/-- The old line up to `m`, the path, then the translated remaining indices. -/
def splice (ℓ : ℤ → ℤ × ℤ) (m m' : ℤ)
    (S : Planar.squareLattice.Walk (ℓ m) (ℓ m')) (i : ℤ) : ℤ × ℤ :=
  if i ≤ m then ℓ i
  else if i ≤ m + S.length then S.getVert (i - m).toNat
  else ℓ (i - S.length + m' - m)

variable (S : Planar.squareLattice.Walk (ℓ m) (ℓ m'))

theorem splice_left {i : ℤ} (hi : i ≤ m) : splice ℓ m m' S i = ℓ i := by
  simp only [splice, ite_eq_left hi]

theorem splice_middle {i : ℤ} (hi : m ≤ i) (hi' : i ≤ m + S.length) :
    splice ℓ m m' S i = S.getVert (i - m).toNat := by
  by_cases h : i ≤ m
  · have : i = m := by omega
    subst i
    simp only [splice_left S le_rfl, sub_self, Int.toNat_zero, Walk.getVert_zero]
  · simp only [splice, ite_eq_right h, ite_eq_left hi']

theorem splice_right {i : ℤ} (hi : m + S.length ≤ i) :
    splice ℓ m m' S i = ℓ (i - S.length + m' - m) := by
  by_cases h : i ≤ m + S.length
  · have he : i = m + S.length := by omega
    subst i
    rw [splice_middle S (by omega) le_rfl]
    have e : m + (S.length : ℤ) - m = S.length := by omega
    rw [e, Int.toNat_natCast, Walk.getVert_length]
    congr 1; omega
  · have hm : ¬ i ≤ m := by omega
    simp only [splice, ite_eq_right hm, ite_eq_right h]

theorem splice_adj (hℓ : Planar.IsLine Planar.squareLattice ℓ) :
    ∀ i, Planar.squareLattice.Adj (splice ℓ m m' S i) (splice ℓ m m' S (i + 1)) := by
  intro i
  by_cases hi : i < m
  · rw [splice_left S (by omega), splice_left S (by omega)]
    exact hℓ.adj i
  · by_cases hi' : i < m + S.length
    · rw [splice_middle S (by omega) (by omega), splice_middle S (by omega) (by omega)]
      have e : (i + 1 - m).toNat = (i - m).toNat + 1 := by omega
      rw [e]
      exact S.adj_getVert_succ (by omega)
    · rw [splice_right S (by omega), splice_right S (by omega)]
      convert hℓ.adj (i - S.length + m' - m) using 2
      omega

/-- Interior vertices of a path whose only wall contacts are its endpoints are off the wall. -/
theorem path_interior_notMem (hS : S.IsPath)
    (hSint : ∀ v ∈ S.support, v ∈ Set.range ℓ → v = ℓ m ∨ v = ℓ m')
    {k : ℕ} (hk : 0 < k) (hk' : k < S.length) : S.getVert k ∉ Set.range ℓ := by
  intro h
  rcases hSint _ (S.getVert_mem_support k) h with h | h
  · have he := hS.getVert_injOn (by omega : k ≤ S.length)
      (by omega : 0 ≤ S.length) (h.trans (S.getVert_zero).symm)
    omega
  · have he := hS.getVert_injOn (by omega : k ≤ S.length)
      (by omega : S.length ≤ S.length) (h.trans S.getVert_length.symm)
    omega

/-- The splice has no new repeated vertices. -/
theorem splice_injective (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hmm' : m < m') (hS : S.IsPath)
    (hSint : ∀ v ∈ S.support, v ∈ Set.range ℓ → v = ℓ m ∨ v = ℓ m') :
    Function.Injective (splice ℓ m m' S) := by
  have hs : ∀ {i : ℤ}, m < i → i < m + S.length →
      splice ℓ m m' S i ∉ Set.range ℓ := by
    intro i hi hi'
    rw [splice_middle S (by omega) (by omega)]
    exact path_interior_notMem S hS hSint (by omega) (by omega)
  have hl : ∀ {i : ℤ}, i ≤ m → splice ℓ m m' S i ∈ Set.range ℓ := by
    intro i hi; exact ⟨i, (splice_left S hi).symm⟩
  have hr : ∀ {i : ℤ}, m + S.length ≤ i → splice ℓ m m' S i ∈ Set.range ℓ := by
    intro i hi; exact ⟨_, (splice_right S hi).symm⟩
  intro a b hab
  by_cases ha : a ≤ m
  · by_cases hb : b ≤ m
    · rw [splice_left S ha, splice_left S hb] at hab
      exact hℓ.injective hab
    · by_cases hb' : b < m + S.length
      · exact (hs (by omega) hb' (hab ▸ hl ha)).elim
      · rw [splice_left S ha, splice_right S (by omega)] at hab
        have := hℓ.injective hab
        omega
  · by_cases ha' : a < m + S.length
    · by_cases hb : b ≤ m
      · exact (hs (by omega) ha' (hab.symm ▸ hl hb)).elim
      · by_cases hb' : b < m + S.length
        · rw [splice_middle S (by omega) (by omega),
            splice_middle S (by omega) (by omega)] at hab
          have := hS.getVert_injOn (by omega : (a - m).toNat ≤ S.length)
            (by omega : (b - m).toNat ≤ S.length) hab
          omega
        · exact (hs (by omega) ha' (hab.symm ▸ hr (by omega))).elim
    · by_cases hb : b ≤ m
      · rw [splice_right S (by omega), splice_left S hb] at hab
        have := hℓ.injective hab
        omega
      · by_cases hb' : b < m + S.length
        · exact (hs (by omega) hb' (hab ▸ hr (by omega))).elim
        · rw [splice_right S (by omega), splice_right S (by omega)] at hab
          have := hℓ.injective hab
          omega

theorem splice_isLine (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hmm' : m < m') (hS : S.IsPath)
    (hSint : ∀ v ∈ S.support, v ∈ Set.range ℓ → v = ℓ m ∨ v = ℓ m') :
    Planar.IsLine Planar.squareLattice (splice ℓ m m' S) :=
  ⟨splice_adj S hℓ, splice_injective S hℓ hmm' hS hSint⟩

/-- Column finiteness survives replacement of a finite interval. -/
theorem splice_columnFinite (hc : Planar.ColumnFinite ℓ) :
    Planar.ColumnFinite (splice ℓ m m' S) := by
  intro M
  have ht : {i : ℤ | (ℓ (i - S.length + m' - m)).1 = M}.Finite :=
    (hc M).preimage (fun a _ b _ h => by omega)
  apply ((hc M).union ((Set.finite_Icc m (m + S.length)).union ht)).subset
  intro i hi
  by_cases h : i ≤ m
  · left
    simpa only [Set.mem_ofPred_eq, splice_left S h] using hi
  · right
    by_cases h' : i ≤ m + S.length
    · left; exact ⟨by omega, h'⟩
    · right
      change (ℓ (i - S.length + m' - m)).1 = M
      change (splice ℓ m m' S i).1 = M at hi
      rw [splice_right S (show m + S.length ≤ i by omega)] at hi
      exact hi

/-- The new line consists of the path and the two unchanged tails. -/
theorem mem_range_splice_iff {v : ℤ × ℤ} :
    v ∈ Set.range (splice ℓ m m' S) ↔
      v ∈ S.support ∨ ∃ n, (n ≤ m ∨ m' ≤ n) ∧ ℓ n = v := by
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : i ≤ m
    · right; exact ⟨i, Or.inl h, (splice_left S h).symm⟩
    · by_cases h' : i ≤ m + S.length
      · left
        rw [splice_middle S (by omega) h']
        exact S.getVert_mem_support _
      · right
        exact ⟨i - S.length + m' - m, Or.inr (by omega),
          (splice_right S (by omega)).symm⟩
  · rintro (hv | ⟨n, hn, rfl⟩)
    · obtain ⟨k, hk, hk'⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      refine ⟨m + k, ?_⟩
      rw [splice_middle S (by omega) (by omega)]
      have e : (m + (k : ℤ) - m).toNat = k := by omega
      rw [e]; exact hk
    · rcases hn with hn | hn
      · exact ⟨n, splice_left S hn⟩
      · refine ⟨n + S.length - m' + m, ?_⟩
        rw [splice_right S (by omega)]
        congr 1; omega

theorem wall_mem_range_splice_iff (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hSint : ∀ v ∈ S.support, v ∈ Set.range ℓ → v = ℓ m ∨ v = ℓ m') (n : ℤ) :
    ℓ n ∈ Set.range (splice ℓ m m' S) ↔ n ≤ m ∨ m' ≤ n := by
  rw [mem_range_splice_iff S]
  constructor
  · rintro (hn | ⟨i, hi, he⟩)
    · rcases hSint _ hn ⟨n, rfl⟩ with h | h
      · exact Or.inl (le_of_eq (hℓ.injective h))
      · exact Or.inr (le_of_eq (hℓ.injective h).symm)
    · rwa [hℓ.injective he] at hi
  · intro h; exact Or.inr ⟨n, h, rfl⟩

end AhlbergHoffman.Ordinary.ChordSeparation
