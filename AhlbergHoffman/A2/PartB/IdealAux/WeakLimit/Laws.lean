/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.Average
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.FiniteState
public import AhlbergHoffman.A2.Statements.AssumptionA2

/-!
# Følner averages of finite-target marked states

The laws used for the stationary limit are averages of translated finite-target states over
centered lattice squares. The environment and retained family are kept in every state.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The centered square of radius `n` in the lattice. -/
def weakSquare (n : ℕ) : Finset WeakVertex :=
  Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)

theorem card_weakSquare (n : ℕ) : (weakSquare n).card = (2 * n + 1) ^ 2 := by
  simp only [weakSquare, Finset.card_product, Int.card_Icc]
  have h : (↑n + 1 - -↑n : ℤ) = ↑(2 * n + 1 : ℕ) := by push_cast; omega
  rw [h, Int.toNat_natCast]
  ring

theorem weakSquare_nonempty (n : ℕ) : (weakSquare n).Nonempty := by
  refine ⟨(0, 0), ?_⟩
  simp [weakSquare]

/-- The law of the marked state aimed at a fixed finite point of the root path. -/
noncomputable def finiteTargetLaw (P : Measure Config) [IsProbabilityMeasure P]
    (G : Config → WeakVertex → ℕ → WeakVertex) (N : ℕ) : ProbabilityMeasure WeakState :=
  ⟨Measure.map (finiteTargetState G N) P, inferInstance⟩

/-- The finite-target law shifted so that the original root `z` becomes the origin. -/
noncomputable def shiftedFiniteTargetLaw (P : Measure Config) [IsProbabilityMeasure P]
    (G : Config → WeakVertex → ℕ → WeakVertex) (N : ℕ) (z : WeakVertex) :
    ProbabilityMeasure WeakState :=
  ⟨Measure.map (weakStateShift z) (finiteTargetLaw P G N : Measure WeakState), inferInstance⟩

/-- The averaged finite-target law on a centered square. -/
noncomputable def averagedFiniteTargetLaw (P : Measure Config) [IsProbabilityMeasure P]
    (G : Config → WeakVertex → ℕ → WeakVertex) (N n : ℕ) : ProbabilityMeasure WeakState :=
  finiteAverage (weakSquare n) (weakSquare_nonempty n)
    (shiftedFiniteTargetLaw P G N)

theorem shiftedFiniteTargetLaw_apply {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G) (N : ℕ)
    (z : WeakVertex) {A : Set WeakState} (hA : MeasurableSet A) :
    (shiftedFiniteTargetLaw P G N z : Measure WeakState) A =
      P ((fun ω => weakStateShift z (finiteTargetState G N ω)) ⁻¹' A) := by
  change (Measure.map (weakStateShift z) (Measure.map (finiteTargetState G N) P)) A = _
  rw [Measure.map_apply (continuous_weakStateShift z).measurable hA,
    Measure.map_apply (measurable_finiteTargetState hG N)
      ((continuous_weakStateShift z).measurable hA)]
  rfl

theorem averagedFiniteTargetLaw_apply {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G) (N n : ℕ)
    {A : Set WeakState} (hA : MeasurableSet A) :
    (averagedFiniteTargetLaw P G N n : Measure WeakState) A =
      ((weakSquare n).card : ℝ≥0∞)⁻¹ *
        ∑ z ∈ weakSquare n,
          P ((fun ω => weakStateShift z (finiteTargetState G N ω)) ⁻¹' A) := by
  rw [averagedFiniteTargetLaw, finiteAverage_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  rw [shiftedFiniteTargetLaw_apply hG N z hA]

end AhlbergHoffman.A2.PartB.Ideal
