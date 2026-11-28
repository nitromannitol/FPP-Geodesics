/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.AllPairs.Geometry
public import AhlbergHoffman.Strict.MI.Rate.Optimization
public import AhlbergHoffman.R413.Glue.Events
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Vertex lower tails at a prescribed scale

The input is just the lower half of the single-pair tail bound. Short displacements are handled
deterministically. Translation uses the actual iid law rather than an added stationarity
assumption.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.AllPairs

/-- Any fixed coefficient is absorbed by a strictly larger power. -/
theorem eventually_const_mul_rpow_le {a d : ℝ} (h : d < a) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D * (n : ℝ) ^ d ≤ (n : ℝ) ^ a := by
  have ht := (tendsto_rpow_atTop (sub_pos.2 h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop D), eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  calc D * (n : ℝ) ^ d ≤ (n : ℝ) ^ (a - d) * (n : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hn0.le _)
    _ = (n : ℝ) ^ a := by rw [← Real.rpow_add hn0]; congr 1; ring

theorem measure_vertex_lower_eq {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (μ : PlaneNorm)
    (u v : ℤ × ℤ) (t : ℝ) :
    P {ω | (passageTime ω u v : ℝ) < μ.1 (toPlane v - toPlane u) - t} =
      P {ω | (passageTime ω 0 (v - u) : ℝ) < μ.1 (toPlane (v - u)) - t} := by
  have heq : {ω | (passageTime ω u v : ℝ) < μ.1 (toPlane v - toPlane u) - t} =
      (fun ω : Config => ω ∘ Bridge.edgeShift u) ⁻¹'
        {ω | (passageTime ω 0 (v - u) : ℝ) < μ.1 (toPlane (v - u)) - t} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, R413.passageTime_shift, sub_add_cancel,
      R413.toPlane_sub]
  rw [heq, R413.measure_preimage_comp_edgeShift hP]

/-- A lower tail at exponent `β < α` controls every vertex pair of distance `O(n)`. -/
theorem vertex_lower_tail_at_scale {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (μ : PlaneNorm)
    {α β C c C₀ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hβα : β < α)
    (hC : 0 ≤ C) (hc : 0 < c) (hC₀ : 1 ≤ C₀)
    (htail : ∀ z : ℤ × ℤ, z ≠ 0 →
      P {ω | (passageTime ω 0 z : ℝ) < μ.1 (toPlane z) - latticeL1 z ^ β} ≤
        ENNReal.ofReal (C * Real.exp (-c * latticeL1 z ^ (1 / 4 : ℝ)))) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : ℤ × ℤ,
      planeL1 (toPlane v - toPlane u) ≤ C₀ * n + 2 →
      P {ω | (passageTime ω u v : ℝ) < μ.1 (toPlane v - toPlane u) - (n : ℝ) ^ α} ≤
        ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ (α / 8))) := by
  have hsmall := eventually_const_mul_rpow_le (show α / 2 < α by linarith only [hα]) (muMax μ)
  have hlarge := eventually_const_mul_rpow_le hβα ((C₀ + 2) ^ β)
  filter_upwards [hsmall, hlarge, eventually_ge_atTop 1] with n hnsmall hnlarge hn1 u v huv
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  let R := planeL1 (toPlane v - toPlane u)
  have hR : 0 ≤ R := Rate.planeL1_nonneg _
  by_cases hshort : R ≤ (n : ℝ) ^ (α / 2)
  · have hmu : μ.1 (toPlane v - toPlane u) ≤ (n : ℝ) ^ α :=
      (seminorm_le_muMax μ _).trans ((mul_le_mul_of_nonneg_left hshort (muMax_nonneg μ)).trans hnsmall)
    have hempty : {ω | (passageTime ω u v : ℝ) < μ.1 (toPlane v - toPlane u) - (n : ℝ) ^ α} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      have hT : 0 ≤ (passageTime ω u v : ℝ) := NNReal.coe_nonneg _
      linarith only [hT, hmu]
    rw [hempty, measure_empty]
    exact bot_le
  · have hlong : (n : ℝ) ^ (α / 2) < R := lt_of_not_ge hshort
    have hRpos : 0 < R := (Real.rpow_pos_of_pos hn0 _).trans hlong
    have hvu : v - u ≠ 0 := by
      intro heq
      have hRzero : R = 0 := by
        dsimp [R]
        rw [← R413.toPlane_sub, heq]
        simp [toPlane, planeL1]
      linarith only [hRpos, hRzero]
    have hdist : R ≤ (C₀ + 2) * n := by
      have htwo : (2 : ℝ) ≤ 2 * n := by linarith only [hn1']
      dsimp [R]
      linarith only [huv, htwo]
    have hthreshold : R ^ β ≤ (n : ℝ) ^ α := by
      calc R ^ β ≤ ((C₀ + 2) * n) ^ β := Real.rpow_le_rpow hR hdist hβ
        _ = (C₀ + 2) ^ β * (n : ℝ) ^ β :=
          Real.mul_rpow (by linarith only [hC₀]) hn0.le
        _ ≤ (n : ℝ) ^ α := hnlarge
    have hpower : (n : ℝ) ^ (α / 8) ≤ R ^ (1 / 4 : ℝ) := by
      calc (n : ℝ) ^ (α / 8) = ((n : ℝ) ^ (α / 2)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul hn0.le]; congr 1; ring
        _ ≤ R ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hn0.le _) hlong.le (by norm_num)
    rw [measure_vertex_lower_eq hP]
    refine (measure_mono (fun ω hω => ?_)).trans ((htail _ hvu).trans ?_)
    · change (passageTime ω 0 (v - u) : ℝ) < μ.1 (toPlane (v - u)) - latticeL1 (v - u) ^ β
      have heq : latticeL1 (v - u) = R := by rw [latticeL1, R413.toPlane_sub]
      rw [heq]
      exact hω.trans_le (sub_le_sub_left hthreshold _)
    · apply ENNReal.ofReal_le_ofReal
      have heq : latticeL1 (v - u) = R := by rw [latticeL1, R413.toPlane_sub]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonpos_left hpower (neg_nonpos.2 hc.le))) hC

end AhlbergHoffman.Strict.AllPairs
