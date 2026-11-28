/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.OrderedStages
import Mathlib.Tactic

/-! # Elementary facts about the source witness

The gauge exponent is below one for `p > 1`; the candidate radius is at least `100 m`; the
tolerance chain `ζ, e, ν` of `sourceRequestData` is positive as soon as the request's `ε` is;
the phase size is at least `1280000/s`, so `σ ≤ s/1280000`.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses2

open AhlbergHoffman.Strict.R415.Closure

theorem chi_lt_one' {p : ℝ} (hp : 1 < p) : chi p < 1 := by
  unfold chi
  rw [div_lt_one (by linarith)]
  linarith

/-- **The gauge exponent is below one.** -/
theorem gaugeExponent_lt_one {p : ℝ} (hp : 1 < p) : gaugeExponent p < 1 := by
  unfold gaugeExponent
  have h1 := P10.initializationExponent_lt_one hp
  have h2 := chi_lt_one' hp
  have h3 : max (P10.initializationExponent p) (chi p) < 1 := max_lt h1 h2
  linarith

theorem candidateRadius_ge (H m : ℕ) : 100 * m ≤ candidateRadius H m := by
  unfold candidateRadius
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem zeta_pos {ε H : ℝ} (hε : 0 < ε) (hH : 0 ≤ H) : 0 < min 1 (ε / (100 * (H + 1))) :=
  lt_min one_pos (div_pos hε (by positivity))

theorem e_pos {ζ q : ℝ} (hζ : 0 < ζ) (hq : 0 ≤ q) :
    0 < min ζ (1 / 4 * ζ / (100 * (4 * (q + 2) + 3))) :=
  lt_min hζ (div_pos (by positivity) (by positivity))

theorem nu_pos {e W : ℝ} (he : 0 < e) : 0 < min 1 (e / (10 * 4 * (|W| + 1))) :=
  lt_min one_pos (div_pos he (by positivity))

/-- The fine cone parameter `θh` is positive once the second cone margin is. -/
theorem theta_pos {m2 A a b : ℝ} (hm2 : 0 < m2) (hA : 0 ≤ A) :
    0 < min (1 / 2) (min (m2 / (100 * (4 * A + m2 + 1))) (1 / (100 * (8 * (|a| + |b|) + 1)))) :=
  lt_min (by norm_num) (lt_min (div_pos hm2 (by positivity)) (div_pos one_pos (by positivity)))

/-- The phase step is at most `s/1280000`. -/
theorem phaseStep_le {s : ℚ} (hs : 0 < s) :
    (1 : ℝ) / ((128 * s.den * (⌈10000 / (s : ℝ)⌉₊ + 1) : ℕ) : ℝ) ≤ (s : ℝ) / 1280000 := by
  have hs' : (0 : ℝ) < s := Rat.cast_pos.mpr hs
  have hc : 10000 / (s : ℝ) ≤ (⌈10000 / (s : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hcs : 10000 ≤ (s : ℝ) * (⌈10000 / (s : ℝ)⌉₊ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hc hs'.le
    rwa [mul_div_cancel₀ _ hs'.ne'] at this
  have hd : (1 : ℝ) ≤ (s.den : ℝ) := by exact_mod_cast s.den_pos
  have hpos : (0 : ℝ) < ((128 * s.den * (⌈10000 / (s : ℝ)⌉₊ + 1) : ℕ) : ℝ) := by
    have := s.den_pos
    positivity
  rw [div_le_div_iff₀ hpos (by norm_num)]
  push_cast
  have hc0 : (0 : ℝ) ≤ (⌈10000 / (s : ℝ)⌉₊ : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 128 * ((s : ℝ) *
    ((⌈10000 / (s : ℝ)⌉₊ : ℝ) + 1)))]

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses2
