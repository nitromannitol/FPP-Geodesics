/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Helpers: dyadic intervals of `[lo, hi]`

The dyadic points `lo + (hi - lo) * l / 2 ^ t` of depth `t` split `[lo, hi]` into `2 ^ t` open intervals of
length `(hi - lo) / 2 ^ t` (Part I, Section 13). A point of `[lo, hi]` that is not a dyadic point lies in
exactly one open interval of each depth, and two distinct points are separated at large depth.
-/

@[expose] public section

open Set Filter Topology

namespace AhlbergHoffman.Ordinary.DyadicFatouBoundAux

/-- The `l`-th dyadic point of depth `t` of `[lo, hi]`; the `l`-th interval of depth `t` is
`(dyadicPt lo hi t l, dyadicPt lo hi t (l + 1))`. -/
noncomputable def dyadicPt (lo hi : ℝ) (t l : ℕ) : ℝ := lo + (hi - lo) * (l : ℝ) / 2 ^ t

theorem dyadicPt_succ_sub (lo hi : ℝ) (t l : ℕ) :
    dyadicPt lo hi t (l + 1) - dyadicPt lo hi t l = (hi - lo) / 2 ^ t := by
  unfold dyadicPt
  push_cast
  field_simp
  ring

theorem lo_le_dyadicPt {lo hi : ℝ} (h : lo ≤ hi) (t l : ℕ) : lo ≤ dyadicPt lo hi t l := by
  unfold dyadicPt
  have : 0 ≤ (hi - lo) * (l : ℝ) / 2 ^ t := by
    have := sub_nonneg.2 h
    positivity
  linarith

theorem dyadicPt_le_hi {lo hi : ℝ} (h : lo ≤ hi) (t l : ℕ) (hl : l ≤ 2 ^ t) :
    dyadicPt lo hi t l ≤ hi := by
  unfold dyadicPt
  have h2 : (0 : ℝ) < 2 ^ t := by positivity
  have hl' : (l : ℝ) ≤ 2 ^ t := by exact_mod_cast hl
  have : (hi - lo) * (l : ℝ) / 2 ^ t ≤ hi - lo := by
    rw [div_le_iff₀ h2]
    exact mul_le_mul_of_nonneg_left hl' (sub_nonneg.2 h)
  linarith

theorem dyadicPt_le_succ {lo hi : ℝ} (h : lo ≤ hi) (t l : ℕ) :
    dyadicPt lo hi t l ≤ dyadicPt lo hi t (l + 1) := by
  have := dyadicPt_succ_sub lo hi t l
  have : 0 ≤ (hi - lo) / 2 ^ t := by
    have := sub_nonneg.2 h
    positivity
  linarith

/-- The `2 ^ t` intervals of depth `t` have total length `hi - lo`. -/
theorem sum_dyadicPt_sub (lo hi : ℝ) (t : ℕ) :
    ∑ l ∈ Finset.range (2 ^ t), (dyadicPt lo hi t (l + 1) - dyadicPt lo hi t l) = hi - lo := by
  simp only [dyadicPt_succ_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

/-- A point of `[lo, hi]` that is not a dyadic point lies in an open dyadic interval of every depth. -/
theorem exists_dyadic_interval {lo hi x : ℝ} (hx : x ∈ Icc lo hi)
    (hnd : ∀ t l : ℕ, x ≠ dyadicPt lo hi t l) (t : ℕ) :
    ∃ l : ℕ, l < 2 ^ t ∧ dyadicPt lo hi t l < x ∧ x < dyadicPt lo hi t (l + 1) := by
  have hlo : lo < hi := by
    rcases lt_or_eq_of_le (hx.1.trans hx.2) with h | h
    · exact h
    · exfalso
      apply hnd 0 0
      have : x = lo := le_antisymm (h ▸ hx.2) hx.1
      simp [dyadicPt, this]
  have hpos : (0 : ℝ) < hi - lo := sub_pos.2 hlo
  have h2 : (0 : ℝ) < 2 ^ t := by positivity
  set u : ℝ := (x - lo) * 2 ^ t / (hi - lo) with hu
  have hu0 : 0 ≤ u := by
    have := sub_nonneg.2 hx.1
    positivity
  have hu1 : u ≤ 2 ^ t := by
    rw [hu, div_le_iff₀ hpos]
    have := mul_le_mul_of_nonneg_right (show x - lo ≤ hi - lo by linarith [hx.2]) h2.le
    linarith
  have hxu : x = lo + (hi - lo) * u / 2 ^ t := by
    rw [hu]
    field_simp
    ring
  have hfl : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
  have hlt : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  have hne : (⌊u⌋₊ : ℝ) ≠ u := by
    intro h
    apply hnd t ⌊u⌋₊
    unfold dyadicPt
    rw [hxu, h]
  have hlt' : (⌊u⌋₊ : ℝ) < u := lt_of_le_of_ne hfl hne
  refine ⟨⌊u⌋₊, ?_, ?_, ?_⟩
  · exact_mod_cast hlt'.trans_le hu1
  · rw [hxu]
    unfold dyadicPt
    have : (hi - lo) * (⌊u⌋₊ : ℝ) / 2 ^ t < (hi - lo) * u / 2 ^ t := by
      apply div_lt_div_of_pos_right _ h2
      exact mul_lt_mul_of_pos_left hlt' hpos
    linarith
  · rw [hxu]
    unfold dyadicPt
    have : (hi - lo) * u / 2 ^ t < (hi - lo) * ((⌊u⌋₊ + 1 : ℕ) : ℝ) / 2 ^ t := by
      apply div_lt_div_of_pos_right _ h2
      push_cast
      exact mul_lt_mul_of_pos_left hlt hpos
    linarith

/-- Two distinct points are not in a common open dyadic interval of large depth. -/
theorem eventually_not_common_interval (lo hi : ℝ) {x y : ℝ} (hxy : x ≠ y) :
    ∀ᶠ t : ℕ in atTop, ∀ l : ℕ, ¬ (dyadicPt lo hi t l < x ∧ x < dyadicPt lo hi t (l + 1) ∧
      dyadicPt lo hi t l < y ∧ y < dyadicPt lo hi t (l + 1)) := by
  have hlim : Tendsto (fun t : ℕ => (hi - lo) / 2 ^ t) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hd : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
  filter_upwards [hlim.eventually (gt_mem_nhds hd)] with t ht l ⟨h1, h2, h3, h4⟩
  have hlen := dyadicPt_succ_sub lo hi t l
  have : |x - y| < (hi - lo) / 2 ^ t := by
    rw [abs_lt]
    constructor <;> linarith
  linarith

end AhlbergHoffman.Ordinary.DyadicFatouBoundAux
