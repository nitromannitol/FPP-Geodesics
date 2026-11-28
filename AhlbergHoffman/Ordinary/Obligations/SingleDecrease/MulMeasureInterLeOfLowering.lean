/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.R413.Chunk.Path
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Set.Card
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MulMeasureInterLeOfLoweringAuxCount
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MulMeasureInterLeOfLoweringAuxFatou

/-!
# The inequality (9.1)

Source: Part I, Section 9 (the inequality (p_L/2) P(A ∩ C) ≤ k P(C \ A) of (9.1) for a cylinder C).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The inequality (9.1)** (Part I, Section 9). In the setting of the single-edge calculation, for every cylinder event
`C` (measurable and depending only on the weights of a finite set `Λ` of bonds),
`F[0, l] P(A ∩ C) ≤ 2 k P(C \ A)`, i.e. `(p_L/2) P(A ∩ C) ≤ k P(C \ A)`. -/
theorem mul_measure_inter_le_of_lowering (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (l h : ℝ≥0)
    (hh : F (Set.Iic h) < 1 / 64) (a : ℤ × ℤ) (A : Set Config) (hA : MeasurableSet A) (k : ℕ)
    (D : ℕ → Config → Set Edge) (hDm : ∀ n e, MeasurableSet {ω | e ∈ D n ω})
    (hDcard : ∀ n ω, (D n ω).encard ≤ k * n) (hDA : ∀ n, ∀ ω ∈ A, D n ω = ∅)
    (hray : ∀ᵐ ω ∂P, ω ∈ A → ∃ g ∈ rays ω a, Function.Injective g ∧ ∃ i₀ : ℕ, ∀ n i : ℕ, i₀ ≤ i → i < n →
      h < ω (R413.toEdge (g i) (g (i + 1))) →
      ∀ᵐ s ∂(ProbabilityTheory.cond F (Set.Iic l)),
        R413.toEdge (g i) (g (i + 1)) ∈ D n (Function.update ω (R413.toEdge (g i) (g (i + 1))) s))
    (C : Set Config) (hC : MeasurableSet C) (Λ : Finset Edge)
    (hCΛ : ∀ ω ω' : Config, (∀ e ∈ Λ, ω e = ω' e) → (ω ∈ C ↔ ω' ∈ C)) :
    F (Set.Iic l) * P (A ∩ C) ≤ 2 * k * P (C \ A) := by
  have hup : ∀ n : ℕ, ∫⁻ ω in A ∩ C, MulMeasureInterLeOfLoweringAux.resampleSum F D Λ n ω ∂P ≤
      (n : ℝ≥0∞) * ((k : ℝ≥0∞) * P (C \ A)) := fun n => by
    calc ∫⁻ ω in A ∩ C, MulMeasureInterLeOfLoweringAux.resampleSum F D Λ n ω ∂P
        ≤ ∫⁻ ω in C, MulMeasureInterLeOfLoweringAux.resampleSum F D Λ n ω ∂P :=
          lintegral_mono_set Set.inter_subset_right
      _ ≤ ((k * n : ℕ) : ℝ≥0∞) * P (C \ A) :=
          MulMeasureInterLeOfLoweringAux.lintegral_resampleSum_le hPF hA hDm hDcard hDA hC hCΛ n
      _ = (n : ℝ≥0∞) * ((k : ℝ≥0∞) * P (C \ A)) := by
          push_cast
          ring
  have hlow : ∀ᵐ ω ∂P, ω ∈ A ∩ C → ∃ m N : ℕ, ∀ n, N ≤ n →
      F (Set.Iic l) * ((n / 2 - m : ℕ) : ℝ≥0∞) ≤ MulMeasureInterLeOfLoweringAux.resampleSum F D Λ n ω := by
    filter_upwards [MulMeasureInterLeOfLoweringAux.ae_exists_lower_count hPF l h hh a hray Λ] with ω hω hωAC
    obtain ⟨i₀, N, hN⟩ := hω hωAC.1
    exact ⟨i₀ + Λ.card, N, fun n hn => by simpa only [Nat.sub_sub] using hN n hn⟩
  have key := MulMeasureInterLeOfLoweringAux.le_two_mul_of_fatou (P := P) (hA.inter hC)
    (MulMeasureInterLeOfLoweringAux.measurable_resampleSum hDm Λ) (measure_ne_top F _) hup hlow
  simpa only [mul_assoc] using key

end AhlbergHoffman.Ordinary
