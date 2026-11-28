/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.EReal.Inv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Positive lower bounds exclude finite geometric contraction

A numerical step, independent of first-passage percolation and of the road bounds. The finite
initial upper bound and the positive lower bound exclude both infinite values.
-/

public section

open Filter Topology

namespace AhlbergHoffman.Strict.Providers.StageA

/-- An extended-real sequence with a positive real lower bound and a finite real initial
upper bound cannot contract at every step by a fixed real factor in `(0, 1)`. -/
theorem no_finite_positive_contraction (b : ℕ → EReal) (c B ρ : ℝ)
    (hc : 0 < c) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hl : ∀ k, (c : EReal) ≤ b k) (hu : b 0 ≤ (B : EReal))
    (hr : ∀ k, b (k + 1) ≤ (ρ : EReal) * b k) : False := by
  have hb : ∀ k, b k ≤ ((ρ ^ k * B : ℝ) : EReal) := by
    intro k
    induction k with
    | zero => simpa only [pow_zero, one_mul] using hu
    | succ k ih =>
      calc
        b (k + 1) ≤ (ρ : EReal) * b k := hr k
        _ ≤ (ρ : EReal) * ((ρ ^ k * B : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left ih (by exact_mod_cast hρ.le)
        _ = ((ρ ^ (k + 1) * B : ℝ) : EReal) := by
          rw [← EReal.coe_mul]
          congr 1
          ring
  have hs : ∀ k, c ≤ ρ ^ k * B :=
    fun k => EReal.coe_le_coe_iff.mp ((hl k).trans (hb k))
  have ht : Tendsto (fun k : ℕ => ρ ^ k * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁).mul_const B
  exact (not_le_of_gt hc) (ge_of_tendsto ht (Eventually.of_forall hs))

end AhlbergHoffman.Strict.Providers.StageA
