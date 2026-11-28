/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.Residues
public import AhlbergHoffman.Strict.R415.P4.Probability.RowCounting
import Mathlib.Tactic

/-! # The literal event of a bad selected row and omission set -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.Strict.R415.P4

variable {Ω : Type*} [MeasurableSpace Ω]

def extendRow {k : ℕ} (j : Fin k → ℤ) (i : ℕ) : ℤ := if h : i < k then j ⟨i, h⟩ else 0

def rowVariation (N : ℕ) (j : ℕ → ℤ) : ℕ :=
  ∑ i ∈ range (N - 1), (j (i + 1) - j i).natAbs

def rowChoiceEvent (Q : Measure Ω) (W : ℕ → ℕ → ℤ → Ω → ℝ)
    (N n : ℕ) (δ η ε d : ℝ) (j : ℕ → ℤ) (O : Finset ℕ) : Set Ω :=
  {ω | O ⊆ range N ∧ ((j 0).natAbs : ℝ) ≤ (N : ℝ) ^ d ∧
    (rowVariation N j : ℝ) ≤ δ * N ∧ (O.card : ℝ) ≤ η * N ∧
    ε * N < |∑ i ∈ range N \ O, (W n i (j i) ω - ∫ ω, W n i (j i) ω ∂Q)|}

/-- Quantification precedes all selections from the environment. -/
def RowBad (Q : Measure Ω) (W : ℕ → ℕ → ℤ → Ω → ℝ)
    (N n : ℕ) (δ η ε d : ℝ) : Set Ω :=
  {ω | ∃ j : ℕ → ℤ, ∃ O : Finset ℕ, ω ∈ rowChoiceEvent Q W N n δ η ε d j O}

theorem rowChoiceEvent_congr (Q : Measure Ω) (W : ℕ → ℕ → ℤ → Ω → ℝ)
    (N n : ℕ) (δ η ε d : ℝ) {j j' : ℕ → ℤ}
    (h : ∀ i, i ≤ N → j i = j' i) (O : Finset ℕ) :
    rowChoiceEvent Q W N n δ η ε d j O = rowChoiceEvent Q W N n δ η ε d j' O := by
  have h0 := h 0 (Nat.zero_le N)
  have hv : rowVariation N j = rowVariation N j' := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.1 hi
    rw [h i (by omega), h (i + 1) (by omega)]
  have hs (ω : Ω) :
      (∑ i ∈ range N \ O, (W n i (j i) ω - ∫ ω, W n i (j i) ω ∂Q)) =
      ∑ i ∈ range N \ O, (W n i (j' i) ω - ∫ ω, W n i (j' i) ω ∂Q) := by
    apply sum_congr rfl
    intro i hi
    rw [h i ((mem_range.1 (mem_sdiff.1 hi).1).le)]
  ext ω
  simp only [rowChoiceEvent, mem_ofPred_eq, h0, hv, hs]

theorem rowBad_eq_iUnion (Q : Measure Ω) (W : ℕ → ℕ → ℤ → Ω → ℝ)
    (N n : ℕ) (δ η ε d : ℝ) :
    RowBad Q W N n δ η ε d =
      ⋃ j : Fin (N + 1) → ℤ, ⋃ O : Finset ℕ, rowChoiceEvent Q W N n δ η ε d (extendRow j) O := by
  ext ω
  constructor
  · rintro ⟨j, O, hω⟩
    let f : Fin (N + 1) → ℤ := fun i => j i
    have he := rowChoiceEvent_congr Q W N n δ η ε d
      (j := j) (j' := extendRow f) (fun i hi => by rw [extendRow, dite_eq_left (by omega)]) O
    exact mem_iUnion.2 ⟨f, mem_iUnion.2 ⟨O, he ▸ hω⟩⟩
  · rintro hω
    obtain ⟨j, O, hω⟩ := mem_iUnion₂.1 hω
    exact ⟨extendRow j, O, hω⟩

theorem measurableSet_rowBad (Q : Measure Ω) (W : ℕ → ℕ → ℤ → Ω → ℝ)
    (hW : ∀ n i j, Measurable (W n i j)) (N n : ℕ) (δ η ε d : ℝ) :
    MeasurableSet (RowBad Q W N n δ η ε d) := by
  rw [rowBad_eq_iUnion]
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.iUnion
  intro O
  unfold rowChoiceEvent
  by_cases h : O ⊆ range N ∧ (((extendRow j 0).natAbs : ℝ) ≤ (N : ℝ) ^ d) ∧
      (rowVariation N (extendRow j) : ℝ) ≤ δ * N ∧ (O.card : ℝ) ≤ η * N
  · simp only [h.1, h.2.1, h.2.2.1, h.2.2.2, true_and]
    have hm : Measurable (fun ω => ∑ i ∈ range N \ O,
        (W n i (extendRow j i) ω - ∫ ω, W n i (extendRow j i) ω ∂Q)) :=
      Finset.measurable_sum _ (fun i _ => (hW n i (extendRow j i)).sub_const _)
    exact measurableSet_lt measurable_const hm.norm
  · have hempty : {ω : Ω | O ⊆ range N ∧ ((extendRow j 0).natAbs : ℝ) ≤ (N : ℝ) ^ d ∧
        (rowVariation N (extendRow j) : ℝ) ≤ δ * N ∧ (O.card : ℝ) ≤ η * N ∧
        ε * N < |∑ i ∈ range N \ O, (W n i (extendRow j i) ω - ∫ ω, W n i (extendRow j i) ω ∂Q)|} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, Set.notMem_empty, iff_false]
      rintro ⟨h1, h2, h3, h4, _⟩
      exact h ⟨h1, h2, h3, h4⟩
    rw [hempty]
    exact MeasurableSet.empty

end AhlbergHoffman.Strict.R415.P4
