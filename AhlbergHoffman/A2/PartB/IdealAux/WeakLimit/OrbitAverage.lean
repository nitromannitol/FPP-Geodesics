/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.SquareFolner

/-!
# Translation averages on the marked state space

Translating an orbit average changes only its finite averaging set. The resulting error on any
measurable event is bounded by the proportion of indices in the translated square that leave the
original square.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The translate of a law on marked states. -/
noncomputable def weakStateOrbitLaw (ρ : ProbabilityMeasure WeakState) (z : WeakVertex) :
    ProbabilityMeasure WeakState :=
  ρ.map (weakStateShift z)

/-- The average of the translates of one marked-state law over a centered square. -/
noncomputable def weakStateOrbitAverage (ρ : ProbabilityMeasure WeakState) (n : ℕ) :
    ProbabilityMeasure WeakState :=
  finiteAverage (weakSquare n) (weakSquare_nonempty n) (weakStateOrbitLaw ρ)

/-- Translating a translated law composes the two shifts. -/
theorem weakStateOrbitLaw_map_shift (ρ : ProbabilityMeasure WeakState) (z v : WeakVertex) :
    (weakStateOrbitLaw ρ z).map (weakStateShift v) = weakStateOrbitLaw ρ (z + v) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (weakStateShift v)
      (Measure.map (weakStateShift z) (ρ : Measure WeakState)) =
    Measure.map (weakStateShift (z + v)) (ρ : Measure WeakState)
  rw [Measure.map_map (continuous_weakStateShift v).measurable
    (continuous_weakStateShift z).measurable]
  congr 1
  funext w
  change weakStateShift v (weakStateShift z w) = weakStateShift (z + v) w
  rw [← weakStateShift_add v z w, add_comm]

/-- Translating a square average reindexes its summands by the translated square. -/
theorem weakStateOrbitAverage_map_shift (ρ : ProbabilityMeasure WeakState) (n : ℕ)
    (v : WeakVertex) :
    (weakStateOrbitAverage ρ n).map (weakStateShift v) =
      finiteAverage (weakSquare n) (weakSquare_nonempty n)
        (fun z => weakStateOrbitLaw ρ (z + v)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (weakStateShift v) (weakStateOrbitAverage ρ n : Measure WeakState) =
    (finiteAverage (weakSquare n) (weakSquare_nonempty n)
      (fun z => weakStateOrbitLaw ρ (z + v)) : Measure WeakState)
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (continuous_weakStateShift v).measurable hA,
    weakStateOrbitAverage, finiteAverage_apply, finiteAverage_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  have hmap := weakStateOrbitLaw_map_shift ρ z v
  have hmapM := congrArg (fun μ : ProbabilityMeasure WeakState =>
    (μ : Measure WeakState)) hmap
  rw [← Measure.map_apply (continuous_weakStateShift v).measurable hA]
  exact congrArg (fun μ : Measure WeakState => μ A) hmapM

private theorem sum_le_sum_add_card_sdiff {α : Type*} [DecidableEq α]
    (s t : Finset α) (p : α → ℝ≥0∞) (hp : ∀ x ∈ t \ s, p x ≤ 1) :
    (∑ x ∈ t, p x) ≤ (∑ x ∈ s, p x) + (t \ s).card := by
  have hdecomp : t = (t ∩ s) ∪ (t \ s) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hsum : (∑ x ∈ t, p x) = (∑ x ∈ t ∩ s, p x) + (∑ x ∈ t \ s, p x) := by
    calc
      (∑ x ∈ t, p x) = ∑ x ∈ (t ∩ s) ∪ (t \ s), p x := by
        conv_lhs => rw [hdecomp]
      _ = (∑ x ∈ t ∩ s, p x) + (∑ x ∈ t \ s, p x) := by
        have hdisj : Disjoint (t ∩ s) (t \ s) := by
          rw [Finset.disjoint_left]
          intro x hx hxt
          exact (Finset.mem_sdiff.mp hxt).2 (Finset.mem_inter.mp hx).2
        rw [Finset.sum_union hdisj]
  calc
    (∑ x ∈ t, p x) = (∑ x ∈ t ∩ s, p x) + ∑ x ∈ t \ s, p x := hsum
    _ ≤
        (∑ x ∈ s, p x) + ∑ x ∈ t \ s, (1 : ℝ≥0∞) := by
          apply add_le_add
          · apply Finset.sum_le_sum_of_subset_of_nonneg
              (s := t ∩ s) (t := s) (f := p)
              (by intro x hx; exact (Finset.mem_inter.mp hx).2)
              (by intro x hx hnot; positivity)
          · exact Finset.sum_le_sum fun x hx => hp x hx
    _ = (∑ x ∈ s, p x) + (t \ s).card := by simp

/-- The orbit average is approximately invariant on measurable events. -/
theorem weakStateOrbitAverage_map_shift_apply_le (ρ : ProbabilityMeasure WeakState) (n : ℕ)
    (v : WeakVertex) {A : Set WeakState} :
    ((weakStateOrbitAverage ρ n).map (weakStateShift v) : Measure WeakState) A ≤
      (weakStateOrbitAverage ρ n : Measure WeakState) A +
        ((translatedWeakSquare v n \ weakSquare n).card : ℝ≥0∞) /
          (weakSquare n).card := by
  rw [weakStateOrbitAverage_map_shift]
  change (finiteAverage (weakSquare n) (weakSquare_nonempty n)
      (fun z => weakStateOrbitLaw ρ (z + v)) : Measure WeakState) A ≤
    (finiteAverage (weakSquare n) (weakSquare_nonempty n)
      (weakStateOrbitLaw ρ) : Measure WeakState) A + _
  rw [finiteAverage_apply, finiteAverage_apply]
  let p : WeakVertex → ℝ≥0∞ := fun z =>
    (weakStateOrbitLaw ρ z : Measure WeakState) A
  have hp (z : WeakVertex) : p z ≤ 1 := by
    dsimp [p]
    exact prob_le_one
  have hsum : (∑ z ∈ weakSquare n, p (z + v)) =
      ∑ z ∈ translatedWeakSquare v n, p z := by
    rw [translatedWeakSquare, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro z hz
    simp [Equiv.addRight]
  have hbound := sum_le_sum_add_card_sdiff (weakSquare n)
    (translatedWeakSquare v n) p (fun z hz => hp z)
  have hcard : (weakSquare n).card ≠ 0 := by
    exact Nat.ne_of_gt (weakSquare_nonempty n).card_pos
  change ((weakSquare n).card : ℝ≥0∞)⁻¹ *
      ∑ z ∈ weakSquare n, p (z + v) ≤
    ((weakSquare n).card : ℝ≥0∞)⁻¹ *
      ∑ z ∈ weakSquare n, p z +
        ((translatedWeakSquare v n \ weakSquare n).card : ℝ≥0∞) /
          (weakSquare n).card
  calc
    ((weakSquare n).card : ℝ≥0∞)⁻¹ * ∑ z ∈ weakSquare n, p (z + v) =
        ((weakSquare n).card : ℝ≥0∞)⁻¹ * ∑ z ∈ translatedWeakSquare v n, p z := by rw [hsum]
    _ ≤ ((weakSquare n).card : ℝ≥0∞)⁻¹ *
          ((∑ z ∈ weakSquare n, p z) + (translatedWeakSquare v n \ weakSquare n).card) := by
        exact mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((weakSquare n).card : ℝ≥0∞)⁻¹ * ∑ z ∈ weakSquare n, p z +
          ((translatedWeakSquare v n \ weakSquare n).card : ℝ≥0∞) /
            (weakSquare n).card := by
        rw [mul_add, div_eq_mul_inv]
        have hmul : ((weakSquare n).card : ℝ≥0∞)⁻¹ *
            ((translatedWeakSquare v n \ weakSquare n).card : ℝ≥0∞) =
              ((translatedWeakSquare v n \ weakSquare n).card : ℝ≥0∞) *
                ((weakSquare n).card : ℝ≥0∞)⁻¹ := mul_comm _ _
        rw [hmul, add_comm]

end AhlbergHoffman.A2.PartB.Ideal
