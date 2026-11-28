/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.RowEvents
public import AhlbergHoffman.Strict.R415.P4.Probability.RowEntropy
import Mathlib.Tactic

/-! # Uniform finite bounds on bad rows -/

public noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.Strict.R415.P4

variable {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]

theorem centered_abs_le (X : Ω → ℝ) (B : ℝ≥0) (hB : ∀ ω, |X ω| ≤ B) (ω : Ω) :
    |X ω - ∫ ω, X ω ∂Q| ≤ 2 * B := by
  have hm : |∫ ω, X ω ∂Q| ≤ B := by
    have hb : ∀ᵐ ω ∂Q, ‖X ω‖ ≤ (B : ℝ) :=
      ae_of_all Q fun ω => by simpa only [Real.norm_eq_abs] using hB ω
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const hb)
  calc |X ω - ∫ ω, X ω ∂Q| ≤ |X ω| + |∫ ω, X ω ∂Q| := abs_sub _ _
    _ ≤ B + B := add_le_add (hB ω) hm
    _ = 2 * B := by ring

omit [MeasurableSpace Ω] [IsProbabilityMeasure Q] in
theorem omitted_sum_abs_le (f : ℕ → ℝ) (B : ℝ≥0) (hf : ∀ i, |f i| ≤ 2 * B)
    {N : ℕ} {O : Finset ℕ} (hO : O ⊆ range N) :
    |∑ i ∈ range N \ O, f i| ≤ |∑ i ∈ range N, f i| + 2 * B * O.card := by
  have heq := sum_sdiff_eq_sub (f := f) hO
  have hsum : |∑ i ∈ O, f i| ≤ 2 * B * O.card := by
    calc |∑ i ∈ O, f i| ≤ ∑ i ∈ O, |f i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ O, 2 * (B : ℝ) := sum_le_sum (fun i _ => hf i)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add le_rfl hsum)

theorem rowBad_subset_finite_rows (W : ℕ → ℕ → ℤ → Ω → ℝ)
    (B : ℝ≥0) (hB : ∀ n i j ω, |W n i j ω| ≤ B) (k n : ℕ)
    {δ η ε d : ℝ} (hη : 2 * (B : ℝ) * η ≤ ε / 2) :
    RowBad Q W (k + 1) n δ η ε d ⊆
      ⋃ f ∈ rowFamily k ⌊((k + 1 : ℕ) : ℝ) ^ d⌋₊ ⌊δ * (k + 1 : ℕ)⌋₊,
        {ω | ε / 2 * (k + 1 : ℕ) <
          |∑ i ∈ range (k + 1), (W n i (extendRow f i) ω - ∫ ω, W n i (extendRow f i) ω ∂Q)|} := by
  intro ω hω
  obtain ⟨j, O, hO, hj, hv, hcard, hlarge⟩ := hω
  let f : Fin (k + 1) → ℤ := fun i => j i
  have hfin : f ∈ rowFamily k ⌊((k + 1 : ℕ) : ℝ) ^ d⌋₊ ⌊δ * (k + 1 : ℕ)⌋₊ := by
    apply (mem_rowFamily f).2
    constructor
    · rw [← Int.natCast_natAbs]
      exact_mod_cast (Nat.le_floor hj)
    · have heq : ∑ i, (rowIncrements f i).natAbs = rowVariation (k + 1) j := by
        simpa only [rowIncrements, f, Fin.val_succ, Fin.val_castSucc,
          rowVariation, Nat.add_sub_cancel] using
          (Finset.sum_range (fun i : ℕ => (j (i + 1) - j i).natAbs)).symm
      rw [heq]
      exact Nat.le_floor hv
  apply mem_iUnion₂.2
  refine ⟨f, hfin, ?_⟩
  have heq (ω : Ω) :
      (∑ i ∈ range (k + 1), (W n i (extendRow f i) ω - ∫ ω, W n i (extendRow f i) ω ∂Q)) =
      ∑ i ∈ range (k + 1), (W n i (j i) ω - ∫ ω, W n i (j i) ω ∂Q) := by
    apply sum_congr rfl
    intro i hi
    rw [extendRow, dite_eq_left (mem_range.1 hi)]
  change ε / 2 * (k + 1 : ℕ) <
    |∑ i ∈ range (k + 1), (W n i (extendRow f i) ω - ∫ ω, W n i (extendRow f i) ω ∂Q)|
  rw [heq]
  have hsmall := omitted_sum_abs_le (fun i => W n i (j i) ω - ∫ ω, W n i (j i) ω ∂Q) B
    (fun i => centered_abs_le Q _ B (hB n i (j i)) ω) hO
  have hloss : 2 * (B : ℝ) * O.card ≤ ε / 2 * (k + 1 : ℕ) := by
    calc 2 * (B : ℝ) * O.card ≤ 2 * B * (η * (k + 1 : ℕ)) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
      _ ≤ ε / 2 * (k + 1 : ℕ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _)
  linarith only [hsmall, hloss, hlarge]

theorem measure_rowBad_le (W : ℕ → ℕ → ℤ → Ω → ℝ)
    (hW : ∀ n i j, Measurable (W n i j)) (B : ℝ≥0) (hB0 : 0 < B)
    (hB : ∀ n i j ω, |W n i j ω| ≤ B) (q : ℕ+)
    (hind : ∀ n (j : ℕ → ℤ) (r : Fin (q : ℕ)),
      iIndepFun (fun i : {i : ℕ // i % (q : ℕ) = (r : ℕ)} => W n i (j i)) Q)
    (k n : ℕ) (hN : (q : ℕ) ≤ k + 1) {δ η ε d : ℝ}
    (hε : 0 < ε) (hη : 2 * (B : ℝ) * η ≤ ε / 2) :
    Q (RowBad Q W (k + 1) n δ η ε d) ≤
      ENNReal.ofReal (((rowFamily k ⌊((k + 1 : ℕ) : ℝ) ^ d⌋₊ ⌊δ * (k + 1 : ℕ)⌋₊).card : ℝ) *
        (2 * q * Real.exp (-(ε / 2) ^ 2 * (k + 1 : ℕ) / (4 * q * (B : ℝ) ^ 2)))) := by
  classical
  let A := rowFamily k ⌊((k + 1 : ℕ) : ℝ) ^ d⌋₊ ⌊δ * (k + 1 : ℕ)⌋₊
  have ht (f : Fin (k + 1) → ℤ) := fixed_row_hoeffding Q q hN
    (fun i => W n i (extendRow f i)) (fun i => hW n i (extendRow f i)) B hB0
    (fun i => hB n i (extendRow f i)) (hind n (extendRow f)) (range (k + 1))
    (Finset.Subset.refl _) (half_pos hε)
  calc Q (RowBad Q W (k + 1) n δ η ε d)
      ≤ Q (⋃ f ∈ A, {ω | ε / 2 * (k + 1 : ℕ) <
        |∑ i ∈ range (k + 1), (W n i (extendRow f i) ω - ∫ ω, W n i (extendRow f i) ω ∂Q)|}) :=
        measure_mono (rowBad_subset_finite_rows Q W B hB k n hη)
    _ ≤ ∑ f ∈ A, Q {ω | ε / 2 * (k + 1 : ℕ) <
        |∑ i ∈ range (k + 1), (W n i (extendRow f i) ω - ∫ ω, W n i (extendRow f i) ω ∂Q)|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ A, ENNReal.ofReal (2 * q * Real.exp
        (-(ε / 2) ^ 2 * (k + 1 : ℕ) / (4 * q * (B : ℝ) ^ 2))) := sum_le_sum (fun f _ => ht f)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end AhlbergHoffman.Strict.R415.P4
