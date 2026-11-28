/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.WeakTwoProbability
public import AhlbergHoffman.Strict.R415.P4.Probability.LatticeGrid
import Mathlib.Tactic

/-! # The collection bound implies a uniform weak second-moment tail

Only singleton chains and a finite
independent square of observations are used. No finite second moment is asserted.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set Module
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

universe u

/-- The weak second-moment constant depends only on the lattice and the
collection constants, not on the probability space or the iid law. -/
theorem weak_two_collection_uniform
    (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (K : Set Plane) (r₀ C₀ C₁ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (Y : Λ → Ω → ℝ≥0), (∀ z, Measurable (Y z)) → iIndepFun Y Q →
      (∀ z w, IdentDistrib (Y z) (Y w) Q Q) →
      (∀ L, 1 ≤ L → ∀ x,
        (∫⁻ ω, (collectionMaximum Λ Y K r₀ L x ω : ℝ≥0∞) ∂Q) ≤ ENNReal.ofReal (C₀ * L + C₁)) →
      ∀ z (t : ℝ), 0 < t → Q.real {ω | t < (Y z ω : ℝ)} ≤ C * min 1 (1 / t ^ 2) := by
  let b : Basis (Fin 2) ℤ Λ := Classical.choice (lattice_basis_two Λ)
  let D : ℝ := max 1 (‖(b 0 : Plane)‖ + ‖(b 1 : Plane)‖)
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  let A : ℝ := 1 + |C₀| * (D + 1) + |C₁|
  have hA1 : 1 ≤ A := by
    dsimp [A]
    have hprod := mul_nonneg (abs_nonneg C₀) (by linarith only [hD0] : 0 ≤ D + 1)
    linarith only [hprod, abs_nonneg C₁]
  have hA : 0 < A := zero_lt_one.trans_le hA1
  have hC1 : 1 ≤ (16 * A) ^ 2 := by nlinarith only [hA1, sq_nonneg (16 * A - 1)]
  refine ⟨(16 * A) ^ 2, hC1, ?_⟩
  intro Ω _ Q _ Y hY hind hsame hcollection z t ht
  let p : ℝ := Q.real {ω | t < (Y z ω : ℝ)}
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hweak : p ≤ (16 * A) ^ 2 / t ^ 2 := by
    apply weak_two_from_square_maxima hp0 hp1 hA ht
    intro M
    let sites := latticeSquareGrid b M
    have hprob := iid_finite_maximum_probability Q (fun u => Y (sites u))
      (fun u => hY (sites u))
      (hind.precomp (g := sites) (latticeSquareGrid_injective b M)) t p (fun u => by
        have hm := (hsame (sites u) z).measure_mem_eq (s := {v : ℝ≥0 | t < (v : ℝ)})
          (measurableSet_lt measurable_const measurable_coe_nnreal_real)
        exact congrArg ENNReal.toReal hm)
    simp only [Fintype.card_prod, Fintype.card_fin] at hprob
    rw [← hprob]
    let L : ℝ := D * M + 1
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hL : 1 ≤ L := by dsimp [L]; nlinarith only [mul_nonneg hD0 hM0]
    have hbox (u : Fin M × Fin M) : ‖(sites u : Plane) - 0‖ ≤ L := by
      rw [sub_zero]
      calc ‖(sites u : Plane)‖ ≤ (M : ℝ) * (‖(b 0 : Plane)‖ + ‖(b 1 : Plane)‖) :=
          latticeSquareGrid_norm_le b M u
        _ ≤ (M : ℝ) * D := mul_le_mul_of_nonneg_left (le_max_right _ _) hM0
        _ ≤ L := by dsimp [L]; linarith only [hM0]
    have hlinear : C₀ * L + C₁ ≤ A * (M + 1) := by
      have hL0 : 0 ≤ L := zero_le_one.trans hL
      have hLp : L ≤ (D + 1) * (M + 1) := by dsimp [L]; nlinarith only [hD0, hM0]
      have hMp : (1 : ℝ) ≤ M + 1 := by linarith only [hM0]
      calc C₀ * L + C₁ ≤ |C₀| * L + |C₁| :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hL0) (le_abs_self _)
        _ ≤ |C₀| * ((D + 1) * (M + 1)) + |C₁| * (M + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hLp (abs_nonneg _))
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hMp (abs_nonneg C₁))
        _ ≤ A * (M + 1) := by
          have hc : |C₀| * (D + 1) + |C₁| ≤ A := by dsimp [A]; linarith
          convert mul_le_mul_of_nonneg_right hc (by linarith only [hM0] : 0 ≤ (M : ℝ) + 1) using 1
          ring
    exact collection_exceedance_le Q Λ Y hY K r₀ L 0 sites hbox
      (mul_nonneg hA.le (by linarith only [hM0])) ht
      ((hcollection L hL 0).trans (ENNReal.ofReal_le_ofReal hlinear))
  rcases le_total 1 (1 / t ^ 2) with h | h
  · rw [min_eq_left h, mul_one]
    exact hp1.trans hC1
  · rw [min_eq_right h]
    simpa only [div_eq_mul_inv, one_mul] using hweak

end AhlbergHoffman.Strict.R415.P4
