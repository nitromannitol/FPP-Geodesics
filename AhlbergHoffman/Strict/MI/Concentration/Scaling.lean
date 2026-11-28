/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Concentration.Comparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LiminfLimsup

/-! # Clipping and restriction scales for the asymmetric tails -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.MI

open CurvatureVariance.Infra.FPP

def scaleClip (a : ℝ≥0) (z : ℤ × ℤ) : ℝ≥0 :=
  ⟨(a : ℝ) * latticeL1 z ^ (1 / 4 : ℝ),
    mul_nonneg a.coe_nonneg (Real.rpow_nonneg (by unfold latticeL1 planeL1; positivity) _)⟩

def scaleLength (K : ℕ) (z : ℤ × ℤ) : ℕ := K * l1Dist 0 (Bridge.toVertex z)

theorem distance_le_scaleLength {K : ℕ} (hK : 1 ≤ K) (z : ℤ × ℤ) :
    l1Dist 0 (Bridge.toVertex z) ≤ scaleLength K z := by
  unfold scaleLength
  simpa only [one_mul] using Nat.mul_le_mul_right (l1Dist 0 (Bridge.toVertex z)) hK

def scaleRestriction (a : ℝ≥0) (K : ℕ) (hK : 1 ≤ K) (z : ℤ × ℤ) : Config → ℝ :=
  restrictedClippedTime (scaleClip a z) z (scaleLength K z) (distance_le_scaleLength hK z)

theorem coe_scaleLength (K : ℕ) (z : ℤ × ℤ) :
    (scaleLength K z : ℝ) = (K : ℝ) * latticeL1 z := by
  rw [scaleLength, Nat.cast_mul, l1Dist_toVertex]

theorem scaleClip_ge (a : ℝ≥0) {z : ℤ × ℤ} (hz : z ≠ 0) : a ≤ scaleClip a z := by
  change (a : ℝ) ≤ (a : ℝ) * latticeL1 z ^ (1 / 4 : ℝ)
  exact le_mul_of_one_le_right a.coe_nonneg (Real.one_le_rpow (one_le_latticeL1 hz) (by norm_num))

/-- An exponential in a positive power absorbs every polynomial on the integer radii. -/
theorem exists_rpow_exp_bound (s : ℝ) {q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n : ℝ) ^ s * exp (-c * (n : ℝ) ^ q) ≤ C := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ s * exp (-c * (n : ℝ) ^ q)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / q) c hc).comp
      ((tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop)
    apply h.congr'
    filter_upwards with n
    change ((n : ℝ) ^ q) ^ (s / q) * exp (-c * (n : ℝ) ^ q) = _
    rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_div_cancel₀ s hq.ne']
  obtain ⟨B, hB⟩ := hlim.bddAbove_range
  refine ⟨max B 0 + 1, by positivity, fun n => ?_⟩
  exact (hB (mem_range_self n)).trans ((le_max_left B 0).trans (le_add_of_nonneg_right (by norm_num)))

theorem scale_clipping_rate {a R p : ℝ} (ha : 0 < a) (hR : 1 ≤ R) :
    R * (a * R ^ (1 / 4 : ℝ)) ^ (1 - p) =
      a ^ (1 - p) * R ^ (1 - (p - 1) / 4) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  rw [Real.mul_rpow ha.le (Real.rpow_nonneg hRpos.le _), ← Real.rpow_mul hRpos.le]
  have hexp : (1 - p) * (1 / 4 : ℝ) = -(p - 1) / 4 := by ring
  rw [mul_comm (1 / 4 : ℝ) (1 - p), hexp]
  calc R * (a ^ (1 - p) * R ^ (-(p - 1) / 4)) =
      a ^ (1 - p) * (R ^ (1 : ℝ) * R ^ (-(p - 1) / 4)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hRpos]; congr 2; ring

end AhlbergHoffman.Strict.MI
