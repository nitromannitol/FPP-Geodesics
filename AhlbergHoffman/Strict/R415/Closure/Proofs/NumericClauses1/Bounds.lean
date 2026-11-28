/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses2.ThresholdRun
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses2.WitnessFacts
import Mathlib.Tactic

/-! # Elementary bounds for the source tolerances

Each lemma states one inequality between the explicit tolerances of `sourceRequestData`, in the
let-substituted form of the witness, so that a clause closes by unification: the frame precision
is at most `η`; `e`, `a₀`, `ν`, `δ`, `ζ` are small enough for their uses; the menu length `J`
makes `2A/J ≤ e`; and `M₀` makes `coeff · C₀/M₀ ≤ ε/3`.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses1

/-- The frame precision is at most `η`. -/
theorem precision_le {a b η fb : ℝ} (hη : 0 < η) (hfb : 0 ≤ fb) :
    min (min a b) (min η 1) / (10000 * (fb + 1) ^ 6) ≤ η := by
  have hD : 1 ≤ 10000 * (fb + 1) ^ 6 := by
    have : 1 ≤ (fb + 1) ^ 6 := one_le_pow₀ (by linarith)
    linarith
  have hm : min (min a b) (min η 1) ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  by_cases h0 : min (min a b) (min η 1) ≤ 0
  · exact (div_nonpos_of_nonpos_of_nonneg h0 (by linarith)).trans hη.le
  · exact (div_le_self (le_of_lt (not_le.mp h0)) hD).trans hm

/-- `4 (C(q+2)+3) e < c ζ` for `C = 4`, `c = 1/4`. -/
theorem e_bound {ζ q : ℝ} (hζ : 0 < ζ) (hq : 0 ≤ q) :
    4 * ((4 * (q + 2) + 3) * min ζ (1 / 4 * ζ / (100 * (4 * (q + 2) + 3)))) < 1 / 4 * ζ := by
  have hD : 0 < 4 * (q + 2) + 3 := by linarith
  have he : min ζ (1 / 4 * ζ / (100 * (4 * (q + 2) + 3))) ≤ 1 / 4 * ζ / (100 * (4 * (q + 2) + 3)) :=
    min_le_right _ _
  have h1 : (4 * (q + 2) + 3) * min ζ (1 / 4 * ζ / (100 * (4 * (q + 2) + 3))) ≤ 1 / 4 * ζ / 100 := by
    calc (4 * (q + 2) + 3) * min ζ (1 / 4 * ζ / (100 * (4 * (q + 2) + 3)))
        ≤ (4 * (q + 2) + 3) * (1 / 4 * ζ / (100 * (4 * (q + 2) + 3))) :=
          mul_le_mul_of_nonneg_left he hD.le
      _ = 1 / 4 * ζ / 100 := by field_simp
  linarith

/-- The menu length makes `2A/J ≤ e`. -/
theorem J_bound {A e : ℝ} (he : 0 < e) :
    2 * A / ((⌈2 * max A 0 / e⌉₊ + 1 : ℕ) : ℝ) ≤ e := by
  have hJ : (0 : ℝ) < ((⌈2 * max A 0 / e⌉₊ + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hJ]
  have hc : 2 * max A 0 / e ≤ (⌈2 * max A 0 / e⌉₊ : ℝ) := Nat.le_ceil _
  have hc' : 2 * max A 0 ≤ e * (⌈2 * max A 0 / e⌉₊ : ℝ) := by
    rw [div_le_iff₀ he] at hc
    linarith
  have hA : A ≤ max A 0 := le_max_left _ _
  push_cast
  nlinarith

/-- `W a₀ ≤ e`. -/
theorem a0_bound {W e : ℝ} (he : 0 < e) : W * min (1 / 2) (e / (10 * (|W| + 1))) ≤ e := by
  have hpos : 0 < 10 * (|W| + 1) := by positivity
  have ha : 0 ≤ min (1 / 2) (e / (10 * (|W| + 1))) := le_min (by norm_num) (by positivity)
  have hb : min (1 / 2) (e / (10 * (|W| + 1))) ≤ e / (10 * (|W| + 1)) := min_le_right _ _
  calc W * min (1 / 2) (e / (10 * (|W| + 1))) ≤ |W| * min (1 / 2) (e / (10 * (|W| + 1))) :=
        mul_le_mul_of_nonneg_right (le_abs_self W) ha
    _ ≤ |W| * (e / (10 * (|W| + 1))) := mul_le_mul_of_nonneg_left hb (abs_nonneg W)
    _ ≤ (|W| + 1) * (e / (10 * (|W| + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = e / 10 := by field_simp
    _ ≤ e := by linarith

/-- `C W ν ≤ e` for `C = 4`. -/
theorem nu_bound {W e : ℝ} (he : 0 < e) : 4 * W * min 1 (e / (10 * 4 * (|W| + 1))) ≤ e := by
  have hn : 0 ≤ min 1 (e / (10 * 4 * (|W| + 1))) := le_min (by norm_num) (by positivity)
  have hb : min 1 (e / (10 * 4 * (|W| + 1))) ≤ e / (10 * 4 * (|W| + 1)) := min_le_right _ _
  calc 4 * W * min 1 (e / (10 * 4 * (|W| + 1))) ≤ 4 * |W| * min 1 (e / (10 * 4 * (|W| + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self W]) hn
    _ ≤ 4 * |W| * (e / (10 * 4 * (|W| + 1))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ 4 * (|W| + 1) * (e / (10 * 4 * (|W| + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = e / 10 := by field_simp
    _ ≤ e := by linarith

/-- `2 (L + 1) C₀ δ ≤ ε/3`. -/
theorem delta_bound {ε L C : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (hC : 1 ≤ C) :
    2 * (L + 1) * C * min 1 (ε / (100 * (L + 1) * C)) ≤ ε / 3 := by
  have hLC : 0 < (L + 1) * C := by positivity
  have hb : min 1 (ε / (100 * (L + 1) * C)) ≤ ε / (100 * (L + 1) * C) := min_le_right _ _
  calc 2 * (L + 1) * C * min 1 (ε / (100 * (L + 1) * C))
      ≤ 2 * (L + 1) * C * (ε / (100 * (L + 1) * C)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ε / 50 := by field_simp; ring
    _ ≤ ε / 3 := by linarith

/-- `coeff · C₀/M₀ ≤ ε/3` for `M₀ ≥ 100 coeff C₀/ε`. -/
theorem M0_bound {X C ε T Y : ℝ} (hX : 0 ≤ X) (hC : 0 < C) (hε : 0 < ε) :
    X * (C / max 1 (max T (max Y (100 * X * C / ε)))) ≤ ε / 3 := by
  set M := max 1 (max T (max Y (100 * X * C / ε))) with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMX : 100 * X * C / ε ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hMpos : 0 < M := by linarith
  rcases hX.lt_or_eq with hXp | hX0
  · have hXC : 0 < 100 * X * C / ε := by positivity
    calc X * (C / M) = X * C / M := by ring
      _ ≤ X * C / (100 * X * C / ε) := div_le_div_of_nonneg_left (by positivity) hXC hMX
      _ = ε / 100 := by field_simp
      _ ≤ ε / 3 := by linarith
  · rw [← hX0, zero_mul]
    linarith

/-- `(H + 1) ζ ≤ ε/3`. -/
theorem zeta_bound {ε H : ℝ} (hε : 0 < ε) (hH : 0 ≤ H) :
    (H + 1) * min 1 (ε / (100 * (H + 1))) ≤ ε / 3 := by
  have hb : min 1 (ε / (100 * (H + 1))) ≤ ε / (100 * (H + 1)) := min_le_right _ _
  calc (H + 1) * min 1 (ε / (100 * (H + 1))) ≤ (H + 1) * (ε / (100 * (H + 1))) :=
        mul_le_mul_of_nonneg_left hb (by linarith)
    _ = ε / 100 := by field_simp
    _ ≤ ε / 3 := by linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses1
