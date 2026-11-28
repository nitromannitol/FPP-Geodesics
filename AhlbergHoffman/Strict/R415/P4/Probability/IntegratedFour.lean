/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.TailPowerFour
import Mathlib.Tactic

/-! # Selected fourth-power tails have uniformly negligible expectation -/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

universe u

theorem integrated_lattice_fourth_tails
    (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (q : ℕ+) (c : ℝ) (hc : 0 ≤ c) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q],
      ∀ U : Λ → Ω → ℝ≥0, (∀ z, Measurable (U z)) →
      ∀ col : Λ → Fin (q : ℕ),
      (∀ r : Fin (q : ℕ), iIndepFun (fun z : {z : Λ // col z = r} => U z) Q) →
      (∀ t : ℝ, 1 ≤ t → ∀ z, Q {ω | t < (U z ω : ℝ)} ≤ ENNReal.ofReal (A / t ^ 4)) →
      ∀ (N : ℕ) (T : ℝ), 1 ≤ T →
      (∫⁻ ω, admissibleTailMaximum U (fun l => latticeVisitLength 0 l ≤ c * (N + 1 : ℕ)) T ω ∂Q) ≤
        ENNReal.ofReal (C * (N + 1 : ℕ) / T) := by
  classical
  obtain ⟨C₀, hC₀, hSparse⟩ := lattice_sparse_list_estimate.{u} Λ q c hc
  let C : ℝ := 2 * C₀ * (Real.sqrt A + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω _ Q _ U hU col hind htail N T hT
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  let p (t : ℝ) : ℝ≥0 := Real.toNNReal (A / t ^ 4)
  have hpReal (t : ℝ) : (p t : ℝ) = A / t ^ 4 := by
    have ht4 : 0 ≤ t ^ 4 := by nlinarith only [sq_nonneg (t ^ 2)]
    exact Real.coe_toNNReal _ (div_nonneg hA ht4)
  have hlevel (t : ℝ) (ht : T ≤ t) :
      (∫⁻ ω, admissibleMarkedMaximum (thresholdField U t)
        (fun l => latticeVisitLength 0 l ≤ c * (N + 1 : ℕ)) ω ∂Q) ≤
          ENNReal.ofReal ((C₀ * (N + 1 : ℕ)) * Real.sqrt (p t)) := by
    have hi (r : Fin (q : ℕ)) :
        iIndepFun (fun z : {z : Λ // col z = r} => thresholdField U t z) Q := by
      change iIndepFun (fun z : {z : Λ // col z = r} => fun ω => decide (t < (U z ω : ℝ))) Q
      simpa only [Function.comp_def] using
        (hind r).comp (fun _ => fun u : ℝ≥0 => decide (t < (u : ℝ))) (fun _ => measurable_threshold_map t)
    have hp z : Q {ω | thresholdField U t z ω = true} ≤ ENNReal.ofReal (p t : ℝ) := by
      simpa only [thresholdField, decide_eq_true_eq, hpReal] using htail t (hT.trans ht) z
    have hs := hSparse Q (thresholdField U t) (measurable_thresholdField U hU t) col hi N
      (p t : ℝ) (NNReal.coe_nonneg _) hp
    have hmin : min ((N + 1 : ℕ) : ℝ)
        (min ((N + 1 : ℕ) * Real.sqrt (p t)) (((N + 1 : ℕ) : ℝ) ^ 2 * (p t : ℝ))) ≤
          (N + 1 : ℕ) * Real.sqrt (p t) := (min_le_right _ _).trans (min_le_left _ _)
    exact hs.trans (ENNReal.ofReal_le_ofReal (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmin hC₀.le))
  have hb := integrated_tail_of_level_bound_on_Ici Q U hU
    (fun l => latticeVisitLength 0 l ≤ c * (N + 1 : ℕ)) p
    (mul_nonneg hC₀.le (Nat.cast_nonneg _)) hT0.le hlevel
  rw [fourth_power_tail_bracket hA hT0] at hb
  apply hb.trans
  rw [← ENNReal.ofReal_mul (mul_nonneg hC₀.le (Nat.cast_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have hs : 2 * C₀ * Real.sqrt A ≤ C := by dsimp [C]; nlinarith only [hC₀]
  have hm := mul_le_mul_of_nonneg_right hs (div_nonneg (Nat.cast_nonneg (N + 1)) hT0.le)
  convert hm using 1 <;> ring

end AhlbergHoffman.Strict.R415.P4
