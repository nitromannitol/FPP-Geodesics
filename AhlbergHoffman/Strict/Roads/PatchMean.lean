/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.PatchRate
import AhlbergHoffman.Strict.Calibration.Main

/-! # Mean excess of confined patches

The mean rate of the metric interface and the restriction loss
give the initialization exponent before patch concatenation.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Roads

theorem chi_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ chi p := by
  unfold chi
  exact div_nonneg (by norm_num) (by linarith only [hp])

theorem exists_patch_mean_bound {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b : ℝ, 0 < a → 0 < b →
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
        ∀ (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (z : ℤ × ℤ), z ≠ 0 → ∀ (R : ℝ) (m : ℕ),
          ‖frame.toContinuousLinearMap‖ * (latticeL1 z + 9) ≤ R →
          ‖frame.toContinuousLinearMap‖ * m ≤ R → K * latticeL1 z ≤ m →
          latticeL1 z ≤ b * n → a * n ≤ m →
          ∃ hV : Nonempty (RestrictedPath (obliqueBall frame 0 R) 0 z),
            letI := hV
            Integrable (fun ω => (restrictedCost (obliqueBall frame 0 R) 0 z ω : ℝ)) P ∧
            (∫ ω, (restrictedCost (obliqueBall frame 0 R) 0 z ω : ℝ) ∂P) - μ.1 (toPlane z) ≤
              A * (n : ℝ) ^ max (chi p) ((3 - p) / 2) := by
  have hmin := Calibration.minEdge_sq_integral_lt_top hPF p hp hMoment
  obtain ⟨K, hK, hb⟩ := exists_patch_polynomial_bound hPF hp hp₂ hMoment hAtom hμ
  obtain ⟨C, hC, hmean⟩ := (MI.mi_holds hPF hp hp₂ hMoment hAtom hμ).2.2.1
  refine ⟨K, hK, fun a b ha hbp => ?_⟩
  obtain ⟨A, hA, hbound⟩ := hb a b ha hbp
  let Cb := C * (1 + b) ^ chi p
  refine ⟨A + Cb, by dsimp only [Cb]; positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with n hn hn1 frame z hz R m hR hm hKm hL hmn
  obtain ⟨hV, hi, hloss⟩ := hn frame z hz R m hR hm hKm hL hmn
  have := hV
  refine ⟨hV, hi, ?_⟩
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hT := Shape.integrable_passageTime hPF hmin 0 z
  have hg : meanPassageTime P z - μ.1 (toPlane z) ≤ Cb * (n : ℝ) ^ chi p := by
    apply (hmean z).2.trans
    calc
      _ ≤ C * ((1 + b) * (n : ℝ)) ^ chi p := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply Real.rpow_le_rpow (by unfold latticeL1 planeL1; positivity) _ (chi_nonneg hp)
        nlinarith only [hL, hn0]
      _ = _ := by rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]; ring
  have hlo : (n : ℝ) ^ ((3 - p) / 2) ≤ (n : ℝ) ^ max (chi p) ((3 - p) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn0 (le_max_right _ _)
  have hchi : (n : ℝ) ^ chi p ≤ (n : ℝ) ^ max (chi p) ((3 - p) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn0 (le_max_left _ _)
  rw [integral_sub hi hT] at hloss
  calc
    _ = ((∫ ω, (restrictedCost (obliqueBall frame 0 R) 0 z ω : ℝ) ∂P) - meanPassageTime P z) +
        (meanPassageTime P z - μ.1 (toPlane z)) := by ring
    _ ≤ A * (n : ℝ) ^ ((3 - p) / 2) + Cb * (n : ℝ) ^ chi p := add_le_add hloss hg
    _ ≤ A * (n : ℝ) ^ max (chi p) ((3 - p) / 2) +
        Cb * (n : ℝ) ^ max (chi p) ((3 - p) / 2) := add_le_add
      (mul_le_mul_of_nonneg_left hlo hA.le)
      (mul_le_mul_of_nonneg_left hchi (by dsimp only [Cb]; positivity))
    _ = _ := by ring

end AhlbergHoffman.Strict.Roads
