/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Usable
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Helpers for `U_n^edge` (display `eq:Un-tail`)

`usableBox b₀ n` is the finite intersection over `[-3n, 3n]²` of `usableFrom b₀ ⌈n/2⌉ x`, and the
polynomial-times-geometric bound tends to zero.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace AhlbergHoffman.Bigeo.Part1

/-- The vertex box `[-3n, 3n]²`. -/
def usableVertices (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-3 * (n : ℤ)) (3 * (n : ℤ)) ×ˢ Finset.Icc (-3 * (n : ℤ)) (3 * (n : ℤ))

theorem card_usableVertices (n : ℕ) : (usableVertices n).card = (6 * n + 1) ^ 2 := by
  unfold usableVertices
  rw [Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

theorem usableFrom_max_one (b₀ : ℝ≥0) (n₀ : ℕ) (x : ℤ × ℤ) :
    usableFrom b₀ (max n₀ 1) x = usableFrom b₀ n₀ x := by
  apply Subset.antisymm
  · intro ω hω y p hp hl
    rcases Nat.eq_zero_or_pos p.length with h | h
    · omega
    · exact hω y p hp (max_le hl h)
  · exact usableFrom_mono b₀ (le_max_left _ _) x

theorem usableBox_eq_iInter (b₀ : ℝ≥0) (n : ℕ) :
    usableBox b₀ n = ⋂ x ∈ usableVertices n, usableFrom b₀ ⌈(n : ℝ) / 2⌉₊ x := by
  ext ω
  simp only [usableBox, mem_ofPred_eq, mem_iInter, usableVertices,
    Finset.mem_product, Finset.mem_Icc, usableFrom]
  have key : ∀ m : ℕ, n ≤ 2 * m ↔ ⌈(n : ℝ) / 2⌉₊ ≤ m := by
    intro m
    rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : n ≤ 2 * m ↔ n ≤ m * 2)
  constructor
  · intro h x hx y p hp hl
    refine h x ?_ ?_ y p hp ((key _).2 hl)
    · rw [abs_le]; omega
    · rw [abs_le]; omega
  · intro h x h1 h2 y p hp hl
    refine h x ⟨⟨?_, ?_⟩, ?_, ?_⟩ y p hp ((key _).1 hl) <;>
      first | (have := abs_le.1 h1; omega) | (have := abs_le.1 h2; omega)

theorem tendsto_polyGeom (c : ℝ) (h0 : 0 ≤ c) (h1 : c < 1) :
    Tendsto (fun n : ℕ => (6 * (n : ℝ) + 1) ^ 2 * c ^ ⌈(n : ℝ) / 2⌉₊ / (1 - c)) atTop (𝓝 0) := by
  set s := Real.sqrt c with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = c := Real.sq_sqrt h0
  have hs1 : s < 1 := by nlinarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * s ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by rw [abs_of_nonneg hs0]; exact hs1)
  have hlim' : Tendsto (fun n : ℕ => 49 * ((n : ℝ) ^ 2 * s ^ n) / (1 - c)) atTop (𝓝 0) := by
    simpa using (hlim.const_mul 49).div_const (1 - c)
  have h1c : 0 < 1 - c := by linarith
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : c ^ ⌈(n : ℝ) / 2⌉₊ ≤ s ^ n := by
    rw [← hss, ← pow_mul]
    apply pow_le_pow_of_le_one hs0 hs1.le
    have : (n : ℝ) / 2 ≤ ⌈(n : ℝ) / 2⌉₊ := Nat.le_ceil _
    have : (n : ℝ) ≤ 2 * ⌈(n : ℝ) / 2⌉₊ := by linarith
    exact_mod_cast (by exact_mod_cast this : n ≤ 2 * ⌈(n : ℝ) / 2⌉₊)
  have hsn : 0 ≤ s ^ n := by positivity
  have hp2 : (6 * (n : ℝ) + 1) ^ 2 ≤ 49 * (n : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff_of_pos_right h1c]
  calc (6 * (n : ℝ) + 1) ^ 2 * c ^ ⌈(n : ℝ) / 2⌉₊
      ≤ (49 * (n : ℝ) ^ 2) * s ^ n :=
        mul_le_mul hp2 hpow (by positivity) (by positivity)
    _ = 49 * ((n : ℝ) ^ 2 * s ^ n) := by ring

end AhlbergHoffman.Bigeo.Part1
