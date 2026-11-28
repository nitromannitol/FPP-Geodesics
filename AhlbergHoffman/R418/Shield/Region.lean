/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Three

/-!
# The corridor between two disjoint rays

Two disjoint paths `A`, `C` (lattice coordinates) from `(0, a)` and `(0, c)`, `a < c`, staying in
`{s > 0}` after their start and going to `s = +∞`, together with the base interval
`{0} × [a, c]`, form a proper simple line (`cline`): in along `A`, up the base, out along `C`. Its
right side is the corridor region `W`:

* `isRightOf_base`: the points `(1, t)`, `a < t < c`, off the line are on the right;
* `isLeftOf_neg`, `isLeftOf_far`: points with `s < 0`, and points with `s ≤ N` beyond the
  transverse range of the line in `{s ≤ N}`, are on the left;
* `right_bounds`: hence right points with `s ≤ N` have `1 ≤ s` and `|t| ≤ R`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Shield

open Planar

/-- The corridor line: in along `A` reversed, up the base `{0} × [a, c]`, out along `C`. -/
def cline (A C : ℕ → ℤ × ℤ) (a c : ℤ) : ℤ → ℤ × ℤ := fun n =>
  if n ≤ 0 then A n.natAbs else if n ≤ c - a then (0, a + n) else C (n - (c - a)).toNat

/-- Two disjoint paths from the base line bounding a corridor. -/
structure Corridor (A C : ℕ → ℤ × ℤ) (a c : ℤ) : Prop where
  hac : a < c
  adjA : ∀ n, squareLattice.Adj (A n) (A (n + 1))
  adjC : ∀ n, squareLattice.Adj (C n) (C (n + 1))
  injA : Function.Injective A
  injC : Function.Injective C
  A0 : A 0 = (0, a)
  C0 : C 0 = (0, c)
  sA : ∀ n, 1 ≤ n → 0 < (A n).1
  sC : ∀ n, 1 ≤ n → 0 < (C n).1
  disj : ∀ i j, A i ≠ C j
  tA : Tendsto (fun n => (A n).1) atTop atTop
  tC : Tendsto (fun n => (C n).1) atTop atTop

variable {A C : ℕ → ℤ × ℤ} {a c : ℤ}

theorem cline_nonpos {n : ℤ} (hn : n ≤ 0) : cline A C a c n = A n.natAbs := by
  simp [cline, hn]

theorem cline_base {n : ℤ} (hn0 : 0 ≤ n) (hn : n ≤ c - a) (hA : A 0 = (0, a)) :
    cline A C a c n = (0, a + n) := by
  rcases hn0.lt_or_eq with h | h
  · simp [cline, not_le.2 h, hn]
  · subst h; simp [cline, hA]

theorem cline_pos {n : ℤ} (hn : c - a ≤ n) (hac : a < c) (hC : C 0 = (0, c)) :
    cline A C a c n = C (n - (c - a)).toNat := by
  rcases hn.lt_or_eq with h | h
  · simp [cline, show ¬ n ≤ 0 by omega, not_le.2 h]
  · subst h; simp [cline, show ¬ c - a ≤ 0 by omega, hC]

theorem A_one (h : Corridor A C a c) : A 1 = (1, a) := by
  have hadj : squareLattice.Adj (0, a) (A 1) := h.A0 ▸ h.adjA 0
  have hs := h.sA 1 le_rfl
  rw [squareLattice_adj_iff] at hadj
  refine Prod.ext ?_ ?_ <;> simp only at hadj ⊢ <;> omega

theorem C_one (h : Corridor A C a c) : C 1 = (1, c) := by
  have hadj : squareLattice.Adj (0, c) (C 1) := h.C0 ▸ h.adjC 0
  have hs := h.sC 1 le_rfl
  rw [squareLattice_adj_iff] at hadj
  refine Prod.ext ?_ ?_ <;> simp only at hadj ⊢ <;> omega

theorem fst_nonneg_A (h : Corridor A C a c) (n : ℕ) : 0 ≤ (A n).1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h.A0]
  · exact (h.sA n hn).le

theorem fst_nonneg_C (h : Corridor A C a c) (n : ℕ) : 0 ≤ (C n).1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h.C0]
  · exact (h.sC n hn).le

theorem mem_range_cline {v : ℤ × ℤ} (h : Corridor A C a c) :
    v ∈ range (cline A C a c) ↔ v ∈ range A ∨ v ∈ range C ∨ (v.1 = 0 ∧ a ≤ v.2 ∧ v.2 ≤ c) := by
  constructor
  · rintro ⟨n, rfl⟩
    by_cases h0 : n ≤ 0
    · rw [cline_nonpos h0]; exact Or.inl ⟨_, rfl⟩
    by_cases h1 : n ≤ c - a
    · rw [cline_base (by omega) h1 h.A0]; exact Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)
    · rw [cline_pos (by omega) h.hac h.C0]; exact Or.inr (Or.inl ⟨_, rfl⟩)
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨-(k : ℤ), by rw [cline_nonpos (by omega)]; simp⟩
    · refine ⟨k + (c - a), ?_⟩
      rw [cline_pos (by omega) h.hac h.C0]; congr 1; omega
    · refine ⟨v.2 - a, ?_⟩
      rw [cline_base (by omega) (by omega) h.A0]; ext <;> simp [h1]

theorem fst_nonneg_of_mem (h : Corridor A C a c) {v : ℤ × ℤ} (hv : v ∈ range (cline A C a c)) :
    0 ≤ v.1 := by
  rcases (mem_range_cline h).1 hv with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨h1, -, -⟩
  · exact fst_nonneg_A h k
  · exact fst_nonneg_C h k
  · rw [h1]

theorem cline_pos_nat (h : Corridor A C a c) (k : ℕ) : cline A C a c (k + (c - a)) = C k := by
  rw [cline_pos (by omega) h.hac h.C0]; congr 1; omega

theorem isLine_cline (h : Corridor A C a c) : IsLine squareLattice (cline A C a c) := by
  have hac := h.hac
  refine ⟨fun n => ?_, fun m n hmn => ?_⟩
  · by_cases h0 : n + 1 ≤ 0
    · rw [cline_nonpos h0, cline_nonpos (by omega)]
      have := h.adjA (n + 1).natAbs
      rw [show (n + 1).natAbs + 1 = n.natAbs by omega] at this
      exact this.symm
    by_cases h1 : n + 1 ≤ c - a
    · rw [cline_base (by omega) h1 h.A0]
      by_cases h2 : n = -1
      · subst h2
        rw [cline_nonpos (by omega)]
        simp [A_one h, squareLattice_adj_iff]
      · rw [cline_base (by omega) (by omega) h.A0, squareLattice_adj_iff]; simp; omega
    · rw [cline_pos (by omega) h.hac h.C0, cline_pos (by omega) h.hac h.C0,
        show (n + 1 - (c - a)).toNat = (n - (c - a)).toNat + 1 by omega]
      exact h.adjC _
  · -- injectivity, by the three pieces
    have hpiece : ∀ k : ℤ, (k ≤ 0 ∧ cline A C a c k = A k.natAbs) ∨
        (0 ≤ k ∧ k ≤ c - a ∧ cline A C a c k = (0, a + k)) ∨
        (c - a ≤ k ∧ cline A C a c k = C (k - (c - a)).toNat) := by
      intro k
      by_cases h0 : k ≤ 0
      · exact Or.inl ⟨h0, cline_nonpos h0⟩
      by_cases h1 : k ≤ c - a
      · exact Or.inr (Or.inl ⟨by omega, h1, cline_base (by omega) h1 h.A0⟩)
      · exact Or.inr (Or.inr ⟨by omega, cline_pos (by omega) h.hac h.C0⟩)
    have hAs : ∀ k : ℕ, (A k).1 = 0 → k = 0 := fun k hk => by
      by_contra hne; have := h.sA k (by omega); omega
    have hCs : ∀ k : ℕ, (C k).1 = 0 → k = 0 := fun k hk => by
      by_contra hne; have := h.sC k (by omega); omega
    rcases hpiece m with ⟨hm, em⟩ | ⟨hm0, hm1, em⟩ | ⟨hm, em⟩ <;>
      rcases hpiece n with ⟨hn, en⟩ | ⟨hn0, hn1, en⟩ | ⟨hn, en⟩ <;>
      rw [em, en] at hmn
    · have := h.injA hmn; omega
    · have h1 := hAs _ (by rw [hmn])
      rw [h1, h.A0] at hmn; simp at hmn; omega
    · exact absurd hmn (h.disj _ _)
    · have h1 := hAs _ (by rw [← hmn])
      rw [h1, h.A0] at hmn; simp at hmn; omega
    · simp at hmn; omega
    · have h1 := hCs _ (by rw [← hmn])
      rw [h1, h.C0] at hmn; simp at hmn; omega
    · exact absurd hmn.symm (h.disj _ _)
    · have h1 := hCs _ (by rw [hmn])
      rw [h1, h.C0] at hmn; simp at hmn; omega
    · have := h.injC hmn; omega

theorem columnFinite_cline (h : Corridor A C a c) : ColumnFinite (cline A C a c) := by
  have hac := h.hac
  refine columnFinite_of_tendsto ?_ ?_
  · refine h.tA.congr fun n => ?_
    rw [cline_nonpos (by omega)]; simp
  · have hshift : Tendsto (fun n : ℕ => ((n : ℤ) - (c - a)).toNat) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b + (c - a).toNat, fun n hn => by omega⟩
    refine (h.tC.comp hshift).congr' ?_
    filter_upwards [eventually_ge_atTop (c - a).toNat] with n hn
    simp only [Function.comp]
    rw [cline_pos (by omega) h.hac h.C0]

theorem notMem_of_fst_neg (h : Corridor A C a c) {v : ℤ × ℤ} (hv : v.1 < 0) :
    v ∉ range (cline A C a c) := fun hm => by
  have := fst_nonneg_of_mem h hm; omega

/-- Points with `s < 0` are on the left. -/
theorem isLeftOf_neg (h : Corridor A C a c) {z : ℤ × ℤ} (hz : z.1 < 0) :
    IsLeftOf (cline A C a c) z := by
  have hac := h.hac
  have hL := isLine_cline h
  have hcf := columnFinite_cline h
  have e0 : cline A C a c 0 = (0, a) := by rw [cline_nonpos le_rfl]; simpa using h.A0
  have e1 : cline A C a c (0 + 1) = (0, a + 1) := by
    rw [cline_base (by omega) (by omega) h.A0]; simp
  have em : cline A C a c (0 - 1) = (1, a) := by
    rw [cline_nonpos (by omega)]; simpa using A_one h
  have hy : squareLattice.Adj (cline A C a c 0) (-1, a) := by
    rw [e0]; simp [squareLattice_adj_iff]
  have hleft : IsLeftOf (cline A C a c) (-1, a) := by
    refine (isLeftOf_iff hL hcf hy (notMem_of_fst_neg h (by simp))).2 ?_
    rw [e0, e1, em]
    have : (((0 : ℤ), a + 1) - (0, a)) = (0, 1) := by ext <;> simp
    have h2 : (((-1 : ℤ), a) - (0, a)) = (-1, 0) := by ext <;> simp
    have h3 : (((1 : ℤ), a) - (0, a)) = (1, 0) := by ext <;> simp
    rw [this, h2, h3]
    decide
  -- walk from `(-1, a)` to `z` inside `{s < 0}`
  refine hleft.of_walk ((hWalk a (-1) z.1).append (vWalk z.1 a z.2) |>.copy rfl
    (by simp)) fun v hv => notMem_of_fst_neg h ?_
  rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.mem_support_append_iff] at hv
  rcases hv with hv | hv
  · have := mem_support_hWalk hv; omega
  · have := mem_support_vWalk hv; omega

/-- Points with `s ≤ N` beyond the transverse range of the line in `{s ≤ N}` are on the left. -/
theorem isLeftOf_far (h : Corridor A C a c) {N R : ℤ}
    (hR : ∀ v ∈ range (cline A C a c), v.1 ≤ N → |v.2| ≤ R) {z : ℤ × ℤ} (hzN : z.1 ≤ N)
    (hzR : R < |z.2|) : IsLeftOf (cline A C a c) z := by
  by_cases hz : z.1 < 0
  · exact isLeftOf_neg h hz
  refine (isLeftOf_neg h (z := (-1, z.2)) (by simp)).of_walk
    ((hWalk z.2 (-1) z.1).copy rfl rfl) fun v hv => ?_
  rw [SimpleGraph.Walk.support_copy] at hv
  obtain ⟨hv2, hv1⟩ := mem_support_hWalk hv
  intro hm
  have := hR v hm (by omega)
  rw [hv2] at this
  omega

/-- **The corridor is finite in `{s ≤ N}`** (display `corridorfinite`). -/
theorem right_bounds (h : Corridor A C a c) {N R : ℤ}
    (hR : ∀ v ∈ range (cline A C a c), v.1 ≤ N → |v.2| ≤ R) {z : ℤ × ℤ}
    (hz : IsRightOf (cline A C a c) z) (hzN : z.1 ≤ N) : 1 ≤ z.1 ∧ |z.2| ≤ R := by
  have hL := isLine_cline h
  have hcf := columnFinite_cline h
  have hnot := not_isLeftOf_and_isRightOf hL hcf
  refine ⟨?_, ?_⟩
  · by_contra hlt
    rcases (show z.1 < 0 ∨ z.1 = 0 by omega) with h0 | h0
    · exact hnot z ⟨isLeftOf_neg h h0, hz⟩
    · -- a point of `{s = 0}` off the base is joined to `{s < 0}`
      have hzoff := hz.notMem_range
      have hz' : z + (-1, 0) ∉ range (cline A C a c) := notMem_of_fst_neg h (by simp; omega)
      have hadj : squareLattice.Adj (z + (-1, 0)) z := by
        rw [squareLattice_adj_iff]; simp
      have hl : IsLeftOf (cline A C a c) z :=
        (isLeftOf_neg h (z := z + (-1, 0)) (by simp; omega)).of_walk
          (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil) fun v hv => by
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact hz'
            · exact hzoff
      exact hnot z ⟨hl, hz⟩
  · by_contra hlt
    exact hnot z ⟨isLeftOf_far h hR hzN (not_le.1 hlt), hz⟩

/-- The points just right of the interior of the base are on the right. -/
theorem isRightOf_base (h : Corridor A C a c) {t : ℤ} (hat : a < t) (htc : t < c)
    (hy : ((1 : ℤ), t) ∉ range (cline A C a c)) : IsRightOf (cline A C a c) (1, t) := by
  have hac := h.hac
  have hL := isLine_cline h
  have hcf := columnFinite_cline h
  have hadj : squareLattice.Adj (cline A C a c (t - a)) (1, t) := by
    rw [cline_base (by omega) (by omega) h.A0]; simp [squareLattice_adj_iff]
  refine (isRightOf_iff hL hcf hadj hy).2 ?_
  rw [cline_base (by omega) (by omega) h.A0, cline_base (by omega) (by omega) h.A0,
    cline_base (by omega) (by omega) h.A0]
  have e1 : ((0 : ℤ), a + (t - a - 1)) - (0, a + (t - a)) = (0, -1) := by ext <;> simp; ring
  have e2 : ((1 : ℤ), t) - (0, a + (t - a)) = (1, 0) := by ext <;> simp
  have e3 : ((0 : ℤ), a + (t - a + 1)) - (0, a + (t - a)) = (0, 1) := by ext <;> simp; ring
  rw [e1, e2, e3]
  decide

end AhlbergHoffman.R418.Shield
