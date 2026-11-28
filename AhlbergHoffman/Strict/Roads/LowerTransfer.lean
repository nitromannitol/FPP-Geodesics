/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RestrictionLoss
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The scalar transfer estimate in the positive road bound

The hypotheses are the explicit
original-event, output-event and likelihood second-moment inequalities.
Their geometric and probabilistic proofs are separate.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Roads

theorem saving_transfer_lower_bound {β saving C K q pOriginal pOutput : ℝ}
    (hβ : 0 ≤ β) (hsaving : 0 < saving) (hC : 0 < C) (hK : 1 ≤ K) (hq : q ≤ 1 / 8)
    (hOriginal : pOriginal ≤ C * β / saving)
    (hOutput : 1 - q - 1 / 8 - 2 * C * β / saving ≤ pOutput)
    (hTransfer : pOutput ^ 2 ≤ K * pOriginal) :
    saving / (8 * C * K) ≤ β := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  by_contra hh
  have hlt : β < saving / (8 * C * K) := lt_of_not_ge hh
  have hm := (lt_div_iff₀ (show 0 < 8 * C * K by positivity)).1 hlt
  let t := C * β / saving
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have hKt : K * t < 1 / 8 := by
    dsimp only [t]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hsaving).2
    nlinarith only [hm]
  have ht : t < 1 / 8 := (le_mul_of_one_le_left ht0 hK).trans_lt hKt
  have hp : (1 / 2 : ℝ) ≤ pOutput := by
    change 1 - q - 1 / 8 - 2 * C * β / saving ≤ pOutput at hOutput
    have he : 2 * C * β / saving = 2 * t := by dsimp only [t]; ring
    rw [he] at hOutput
    linarith only [hOutput, hq, ht]
  have hsq : pOutput ^ 2 ≤ K * t :=
    hTransfer.trans (mul_le_mul_of_nonneg_left hOriginal hK0.le)
  nlinarith only [hsq, hp, hKt]

theorem eventually_exceptional_bound_le (C V c a : ℝ) (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, C * V * (n : ℝ) ^ 2 * Real.exp (-c * (a * n)) ≤ 1 / 8 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (c * a) (mul_pos hc ha)).const_mul (C * V)
  simp only [mul_zero] at ht
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hh := (ht.comp hn).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [hh] with n hn'
  simpa only [Function.comp_apply, Real.rpow_two, mul_assoc, neg_mul] using hn'

end AhlbergHoffman.Strict.Roads
