/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.Staircase

/-!
# Abstract form of the wall excess bounds

Part II, Section 3.1. The monotone increments `b_i`, the variables `V_{i,m}` and the
telescoped excess bound only use four properties of the side distance `D` along the staircase (indexed by
`ℤ`): symmetry, the triangle inequality, `D(n, n) = 0` and the four-point inequality for
`a ≤ b ≤ c ≤ d`. This file proves the bounds from these properties, for an arbitrary real function
`D` and a positive period length `L`.
-/

@[expose] public section

open Filter Topology

namespace AhlbergHoffman.A2.Prescribed

/-- Four-point inequality: the increment `D(iL, n) - D((i+1)L, n)` decreases in `n ≥ (i+1)L`. -/
theorem wallExcess_incr_antitone (D : ℤ → ℤ → ℝ) (L : ℤ) (hL : 0 < L)
    (hfour : ∀ a b c d : ℤ, a ≤ b → b ≤ c → c ≤ d → D a d + D b c ≤ D a c + D b d)
    (i n n' : ℤ) (h1 : (i + 1) * L ≤ n) (h2 : n ≤ n') :
    D (i * L) n' - D ((i + 1) * L) n' ≤ D (i * L) n - D ((i + 1) * L) n := by
  have hab : i * L ≤ (i + 1) * L := by nlinarith
  have := hfour (i * L) ((i + 1) * L) n n' hab h1 h2
  linarith

/-- The increments are bounded by the side distance `D_i = D(iL, (i+1)L)`. -/
theorem wallExcess_abs_incr_le (D : ℤ → ℤ → ℝ) (L : ℤ)
    (hsymm : ∀ m n : ℤ, D m n = D n m) (htri : ∀ a b c : ℤ, D a c ≤ D a b + D b c)
    (i n : ℤ) :
    |D (i * L) n - D ((i + 1) * L) n| ≤ D (i * L) ((i + 1) * L) := by
  have h1 := htri (i * L) ((i + 1) * L) n
  have h2 := htri ((i + 1) * L) (i * L) n
  have h3 := hsymm (i * L) ((i + 1) * L)
  rw [abs_le]
  constructor <;> linarith

/-- Summing the telescoping increments of a function over `ℤ` from `-k` to `-1`. -/
theorem wallExcess_sum_telescope (f : ℤ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Icc (-(k : ℤ)) (-1), (f i - f (i + 1)) = f (-(k : ℤ)) - f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hset : Finset.Icc (-((k + 1 : ℕ) : ℤ)) (-1) =
        insert (-((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (-1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : -((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) (-1) := by
      simp only [Finset.mem_Icc]
      omega
    have e : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
    rw [hset, Finset.sum_insert hnot, ih, e]
    ring

/-- The telescoped identity for the excess: with `b_i(h) = D(iL, h) - D((i+1)L, h)`,
`Σ_{i=-k}^{-1} [b_i(0) - b_i(n)] = D(-kL, 0) + D(0, n) - D(-kL, n)`. -/
theorem wallExcess_excess_eq_sum (D : ℤ → ℤ → ℝ) (L : ℤ) (hself : ∀ n : ℤ, D n n = 0)
    (k : ℕ) (n : ℤ) :
    ∑ i ∈ Finset.Icc (-(k : ℤ)) (-1),
        ((D (i * L) 0 - D ((i + 1) * L) 0) - (D (i * L) n - D ((i + 1) * L) n)) =
      D (-(k : ℤ) * L) 0 + D 0 n - D (-(k : ℤ) * L) n := by
  have h1 := wallExcess_sum_telescope (fun i => D (i * L) 0) k
  have h2 := wallExcess_sum_telescope (fun i => D (i * L) n) k
  simp only [zero_mul, hself] at h1 h2
  rw [Finset.sum_sub_distrib]
  linarith

/-- **Abstract wall excess bounds**: the six conclusions of `wall_excess_bounds` from the four
properties of `D` (symmetry, triangle inequality, `D(n, n) = 0`, four-point inequality). -/
theorem wallExcess_abstract (D : ℤ → ℤ → ℝ) (L : ℤ) (hL : 0 < L)
    (hsymm : ∀ m n : ℤ, D m n = D n m) (htri : ∀ a b c : ℤ, D a c ≤ D a b + D b c)
    (hself : ∀ n : ℤ, D n n = 0)
    (hfour : ∀ a b c d : ℤ, a ≤ b → b ≤ c → c ≤ d → D a d + D b c ≤ D a c + D b d)
    (X : ℤ → ℝ)
    (hX : ∀ i : ℤ, IsGLB {t : ℝ | ∃ n : ℤ, (i + 1) * L ≤ n ∧
        t = D (i * L) n - D ((i + 1) * L) n} (X i))
    (V : ℤ → ℕ → ℝ)
    (hV : ∀ (i : ℤ) (m : ℕ), V i m = D (i * L) ((i + m) * L) - D ((i + 1) * L) ((i + m) * L) - X i) :
    (∀ (i n n' : ℤ), (i + 1) * L ≤ n → n ≤ n' →
        D (i * L) n' - D ((i + 1) * L) n' ≤ D (i * L) n - D ((i + 1) * L) n) ∧
      (∀ (i n : ℤ), (i + 1) * L ≤ n →
        |D (i * L) n - D ((i + 1) * L) n| ≤ D (i * L) ((i + 1) * L)) ∧
      (∀ (i : ℤ) (m : ℕ), 1 ≤ m → 0 ≤ V i m ∧ V i m ≤ 2 * D (i * L) ((i + 1) * L)) ∧
      (∀ (i : ℤ) (m : ℕ), 1 ≤ m → V i (m + 1) ≤ V i m) ∧
      (∀ i : ℤ, Tendsto (fun m : ℕ => V i m) atTop (𝓝 0)) ∧
      ∀ (k m : ℕ), 1 ≤ m → m ≤ k → ∀ n : ℤ, 0 ≤ n →
        D (-(k : ℤ) * L) 0 + D 0 n - D (-(k : ℤ) * L) n ≤
          (∑ i ∈ Finset.Icc (-(k : ℤ)) (-(m : ℤ)), V i m) +
            2 * ∑ i ∈ Finset.Icc (-(m : ℤ) + 1) (-1), D (i * L) ((i + 1) * L) := by
  have hanti := wallExcess_incr_antitone D L hL hfour
  have habs := wallExcess_abs_incr_le D L hsymm htri
  -- `X i` is below every increment and above `-D_i`
  have hXle : ∀ (i n : ℤ), (i + 1) * L ≤ n → X i ≤ D (i * L) n - D ((i + 1) * L) n :=
    fun i n hn => (hX i).1 ⟨n, hn, rfl⟩
  have hXge : ∀ i : ℤ, -D (i * L) ((i + 1) * L) ≤ X i := by
    intro i
    refine (hX i).2 ?_
    rintro t ⟨n, -, rfl⟩
    exact (abs_le.1 (habs i n)).1
  have hn_ge : ∀ (i : ℤ) (m : ℕ), 1 ≤ m → (i + 1) * L ≤ (i + m) * L := by
    intro i m hm
    have : (1 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  refine ⟨fun i n n' h1 h2 => hanti i n n' h1 h2, fun i n _ => habs i n, ?_, ?_, ?_, ?_⟩
  · intro i m hm
    have hb := hXle i _ (hn_ge i m hm)
    have hb2 := (abs_le.1 (habs i ((i + m) * L))).2
    have hX2 := hXge i
    rw [hV i m]
    constructor <;> linarith
  · intro i m hm
    have hle : (i + m) * L ≤ (i + ((m + 1 : ℕ) : ℤ)) * L := by push_cast; nlinarith
    have := hanti i ((i + m) * L) ((i + ((m + 1 : ℕ) : ℤ)) * L) (hn_ge i m hm) hle
    rw [hV i m, hV i (m + 1)]
    linarith
  · intro i
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨c, ⟨n₀, hn₀, rfl⟩, -, hc⟩ := (hX i).exists_between (lt_add_of_pos_right (X i) hε)
    refine ⟨max 1 (max n₀ 0 - i).toNat, fun m hm => ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : max n₀ 0 - i ≤ (m : ℤ) := by
      have := le_trans (le_max_right _ _) hm
      omega
    have hnm : n₀ ≤ (i + m) * L := by
      have h0 : 0 ≤ i + (m : ℤ) := by omega
      have h1 : n₀ ≤ i + (m : ℤ) := by omega
      nlinarith
    have hb := hanti i n₀ ((i + m) * L) hn₀ hnm
    have hb2 := hXle i _ (hn_ge i m hm1)
    rw [Real.dist_eq, sub_zero, abs_lt]
    rw [hV i m]
    constructor <;> linarith
  · intro k m hm1 hmk n hn
    have hsum := wallExcess_excess_eq_sum D L hself k n
    have hset : Finset.Icc (-(k : ℤ)) (-1) =
        Finset.Icc (-(k : ℤ)) (-(m : ℤ)) ∪ Finset.Icc (-(m : ℤ) + 1) (-1) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc (-(k : ℤ)) (-(m : ℤ))) (Finset.Icc (-(m : ℤ) + 1) (-1)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hset, Finset.sum_union hdisj] at hsum
    have hfirst : ∑ i ∈ Finset.Icc (-(k : ℤ)) (-(m : ℤ)),
        ((D (i * L) 0 - D ((i + 1) * L) 0) - (D (i * L) n - D ((i + 1) * L) n)) ≤
        ∑ i ∈ Finset.Icc (-(k : ℤ)) (-(m : ℤ)), V i m := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [Finset.mem_Icc] at hi
      have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm1
      have hle0 : (i + m) * L ≤ 0 := by nlinarith
      have h1 : (i + 1) * L ≤ 0 := by nlinarith
      have h2 := hanti i ((i + m) * L) 0 (hn_ge i m hm1) hle0
      have h3 := hXle i n (by linarith)
      rw [hV i m]
      linarith
    have hsecond : ∑ i ∈ Finset.Icc (-(m : ℤ) + 1) (-1),
        ((D (i * L) 0 - D ((i + 1) * L) 0) - (D (i * L) n - D ((i + 1) * L) n)) ≤
        ∑ i ∈ Finset.Icc (-(m : ℤ) + 1) (-1), 2 * D (i * L) ((i + 1) * L) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h1 := (abs_le.1 (habs i 0)).2
      have h2 := (abs_le.1 (habs i n)).1
      linarith
    rw [← Finset.mul_sum] at hsecond
    linarith

end AhlbergHoffman.A2.Prescribed
