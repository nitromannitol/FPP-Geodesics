/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RectangleCrossing
public import AhlbergHoffman.Strict.Roads.RegionEdgeCount
import AhlbergHoffman.Strict.SI.Saving

/-! # Uniform coin and likelihood parameters for the saving interface

The saving probability and the
second-moment constant are chosen before the road geometry and scale.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace AhlbergHoffman.Strict.Roads

theorem exists_si_low_level (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {bHi : ℝ≥0} (hb : weightEssInf F < bHi) : ∃ aLo, si_low_level F bHi aLo := by
  by_cases hzero : F {weightEssInf F} = 0
  · obtain ⟨aLo, ha0, ha1⟩ := exists_between hb
    exact ⟨aLo, Or.inr ⟨hzero, ha0, ha1⟩⟩
  · exact ⟨weightEssInf F, Or.inl ⟨pos_iff_ne_zero.mpr hzero, rfl⟩⟩

theorem siChiSquare_nonneg (F : Measure ℝ≥0) (bHi aLo : ℝ≥0) : 0 ≤ siChiSquare F bHi aLo := by
  unfold siChiSquare siHighMass siLowMass
  positivity

theorem exists_saving_coin_scale (ℓ : Plane →L[ℝ] ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ H : ℝ, 0 < H ∧ ∀ n : ℕ+,
      Real.exp (-θ*(crossingThreshold ℓ n)*H/(n : ℝ)) ≤ 1/8 := by
  let H := 16*(‖ℓ‖+1)/θ
  have hH : 0 < H := div_pos (by positivity) hθ
  have hθH : θ*H = 16*(‖ℓ‖+1) := by dsimp only [H]; field_simp
  refine ⟨H, hH, ?_⟩
  intro n
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hc : (n : ℝ)/(2*(‖ℓ‖+1)) ≤ (crossingThreshold ℓ n : ℝ) := Nat.le_ceil _
  have hc' := (div_le_iff₀ (show 0 < 2*(‖ℓ‖+1) by positivity)).mp hc
  have hfrac : 8 ≤ θ*(crossingThreshold ℓ n)*H/(n : ℝ) := by
    apply (le_div_iff₀ hn).mpr
    rw [show θ*(crossingThreshold ℓ n)*H = (θ*H)*(crossingThreshold ℓ n) by ring, hθH]
    nlinarith only [hc']
  have h8 : 8 ≤ Real.exp 8 := by linarith only [Real.add_one_le_exp (8 : ℝ)]
  have hexp : Real.exp (-(8 : ℝ)) ≤ 1/8 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h8
  apply (Real.exp_le_exp.mpr ?_).trans hexp
  rw [show -θ*(crossingThreshold ℓ n)*H/(n : ℝ) =
    -(θ*(crossingThreshold ℓ n)*H/(n : ℝ)) by ring]
  exact neg_le_neg hfrac

theorem likelihood_exponent_le {C V H ε : ℝ} (hC : 0 ≤ C) {n : ℕ+} (E : Finset Edge)
    (hcard : (E.card : ℝ) ≤ 2*V*(n : ℝ)^2) (hε : ε = H/(n : ℝ)) :
    C*(E.card)*ε^2 ≤ C*2*V*H^2 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  calc
    _ ≤ C*(2*V*(n : ℝ)^2)*ε^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC) (sq_nonneg _)
    _ = _ := by rw [hε]; field_simp

theorem real_likelihood_transfer {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : Set Ω) {K : ℝ} (hK : 0 ≤ K)
    (h : Q A ^ 2 ≤ ENNReal.ofReal K * P A) : Q.real A ^ 2 ≤ K*P.real A := by
  have hh := ENNReal.toReal_mono (by finiteness) h
  change (Q A).toReal ^ 2 ≤ K*(P A).toReal
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] using hh

end AhlbergHoffman.Strict.Roads
