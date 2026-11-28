/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Probability of favorable comparisons

The favorable-root estimate in the ideal cut lemma is an expectation estimate. For a covariant total
comparison, stationarity pairs the probabilities at opposite displacements. Averaging over a
nonempty symmetric finite set gives a probability at least one half. Neither a majority in each
sample nor ergodicity of any individual translation is needed.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace AhlbergHoffman.A2.PartB.Ideal

/-- An almost surely exhaustive pair of events has sum of probabilities at least one. -/
theorem one_le_measureReal_add_of_ae_or {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] {A B : Set Ω}
    (h : ∀ᵐ w ∂Q, w ∈ A ∨ w ∈ B) :
    1 ≤ Q.real A + Q.real B := by
  have huniv : A ∪ B =ᵐ[Q] univ := by
    filter_upwards [h] with w hw
    exact propext (iff_true_intro hw)
  calc
    1 = Q.real (A ∪ B) := by
      rw [measureReal_congr huniv]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
    _ ≤ Q.real A + Q.real B := measureReal_union_le A B

/-- Pairing opposite displacements gives the finite-set half-probability estimate. -/
theorem half_le_average_of_neg_pairs (s : Finset (ℤ × ℤ))
    (hs : s.Nonempty) (hsneg : ∀ d ∈ s, -d ∈ s) (p : ℤ × ℤ → ℝ)
    (hp : ∀ d ∈ s, 1 ≤ p d + p (-d)) :
    (1 / 2 : ℝ) ≤ (∑ d ∈ s, p d) / (s.card : ℝ) := by
  classical
  have hsum : ∑ d ∈ s, p (-d) = ∑ d ∈ s, p d := by
    apply Finset.sum_nbij' (fun d => -d) (fun d => -d) hsneg hsneg
    · intro d _
      exact neg_neg d
    · intro d _
      exact neg_neg d
    · intro d _
      rfl
  have hle : (s.card : ℝ) ≤ 2 * ∑ d ∈ s, p d := by
    calc
      (s.card : ℝ) = ∑ _d ∈ s, (1 : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ d ∈ s, (p d + p (-d)) := Finset.sum_le_sum hp
      _ = 2 * ∑ d ∈ s, p d := by rw [Finset.sum_add_distrib, hsum, two_mul]
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  apply (le_div_iff₀ hcard).mpr
  linarith only [hle]

/-- The reverse comparison at `d` has the same probability as the comparison at `-d`. -/
theorem measureReal_comparison_neg (P : Measure Config) (hP : IsTranslationInvariant P)
    {R : Config → ℤ × ℤ → ℤ × ℤ → Prop}
    (hm : ∀ x y, MeasurableSet {ω | R ω x y})
    (hcov : ∀ᵐ ω ∂P, ∀ z x y,
      R (latticeShift z ω) x y ↔ R ω (x + z) (y + z)) (d : ℤ × ℤ) :
    P.real {ω | R ω (-d) 0} = P.real {ω | R ω 0 d} := by
  have hsets : latticeShift d ⁻¹' {ω | R ω (-d) 0} =ᵐ[P] {ω | R ω 0 d} := by
    filter_upwards [hcov] with ω hω
    apply propext
    simpa only [mem_preimage, mem_ofPred_eq, neg_add_cancel, zero_add] using hω d (-d) 0
  calc
    P.real {ω | R ω (-d) 0} = P.real (latticeShift d ⁻¹' {ω | R ω (-d) 0}) := by
      rw [latticeShift_eq_shift]
      exact congrArg ENNReal.toReal ((hP.measurePreserving_shift d).measure_preimage
        (hm (-d) 0).nullMeasurableSet).symm
    _ = P.real {ω | R ω 0 d} := measureReal_congr hsets

/-- Totality and covariance give the pair estimate with no directional ergodicity premise. -/
theorem one_le_comparison_probability_add_neg (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationInvariant P) {R : Config → ℤ × ℤ → ℤ × ℤ → Prop}
    (hm : ∀ x y, MeasurableSet {ω | R ω x y})
    (hcov : ∀ᵐ ω ∂P, ∀ z x y,
      R (latticeShift z ω) x y ↔ R ω (x + z) (y + z))
    (htotal : ∀ᵐ ω ∂P, ∀ x y, R ω x y ∨ R ω y x) (d : ℤ × ℤ) :
    1 ≤ P.real {ω | R ω d 0} + P.real {ω | R ω (-d) 0} := by
  rw [measureReal_comparison_neg P hP hm hcov d]
  apply one_le_measureReal_add_of_ae_or
  filter_upwards [htotal] with ω hω
  exact hω d 0

/-- A uniformly sampled symmetric displacement has favorable probability at least one half. -/
theorem half_le_average_comparison_probability (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationInvariant P) {R : Config → ℤ × ℤ → ℤ × ℤ → Prop}
    (hm : ∀ x y, MeasurableSet {ω | R ω x y})
    (hcov : ∀ᵐ ω ∂P, ∀ z x y,
      R (latticeShift z ω) x y ↔ R ω (x + z) (y + z))
    (htotal : ∀ᵐ ω ∂P, ∀ x y, R ω x y ∨ R ω y x)
    (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) (hsneg : ∀ d ∈ s, -d ∈ s) :
    (1 / 2 : ℝ) ≤ (∑ d ∈ s, P.real {ω | R ω d 0}) / (s.card : ℝ) :=
  half_le_average_of_neg_pairs s hs hsneg _ fun d _ =>
    one_le_comparison_probability_add_neg P hP hm hcov htotal d

end AhlbergHoffman.A2.PartB.Ideal
