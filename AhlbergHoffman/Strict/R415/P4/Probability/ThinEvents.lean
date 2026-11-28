/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.ThinGeometry
public import AhlbergHoffman.Strict.R415.P4.Probability.TailMaximum
public import AhlbergHoffman.Strict.R415.P4.Probability.LatticeLists
import Mathlib.Tactic

/-! # The literal supremum over admissible thin sequences -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

/-- Strict truncation, retaining atoms at their actual value. -/
def tailValue {Ω ι : Type*} (Y : ι → Ω → ℝ≥0) (T : ℝ) (z : ι) (ω : Ω) : ℝ≥0 :=
  if T < (Y z ω : ℝ) then Y z ω else 0

theorem measurable_tailValue {Ω ι : Type*} [MeasurableSpace Ω]
    (Y : ι → Ω → ℝ≥0) (hY : ∀ z, Measurable (Y z)) (T : ℝ) (z : ι) :
    Measurable (tailValue Y T z) :=
  (hY z).piecewise (measurableSet_lt measurable_const ((hY z).coe_nnreal_real)) measurable_const

/-- The source all-pairs order, thin box, multiplicity, and distinct-site
visit-length assumptions. The visiting list may have a different order. -/
def IsThinSequence {Λ : Submodule ℤ Plane} (E : PlaneMatrix) (H c : ℝ)
    (m₀ N : ℕ) (δ : ℝ) (l : List Λ) : Prop := by
  classical
  exact l.Pairwise (fun (z w : Λ) => ∀ i, -H ≤ (E⁻¹ *ᵥ ((w : Plane)-z)) i) ∧
  (∀ z ∈ l, InThinBox E H c N δ z) ∧
  (∀ z, l.count z ≤ m₀) ∧
  ∃ tour : List Λ, latticeVisitLength 0 tour ≤ c*(N+1 : ℕ) ∧ l.toFinset ⊆ tour.toFinset

/-- The supremum is taken before any observations are selected or pruned.
Occurrences are counted with their original multiplicity. -/
def thinTailMaximum {Ω : Type*} [MeasurableSpace Ω] {Λ : Submodule ℤ Plane}
    (Y : Λ → Ω → ℝ≥0) (E : PlaneMatrix) (H c : ℝ) (m₀ N : ℕ) (δ T : ℝ)
    (ω : Ω) : ℝ≥0∞ := by
  classical
  exact ⨆ l : List Λ, if IsThinSequence E H c m₀ N δ l then
    ((l.map (tailValue Y T · ω)).sum : ℝ≥0∞) else 0

theorem measurable_thinTailMaximum {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (Y : Λ → Ω → ℝ≥0) (hY : ∀ z, Measurable (Y z))
    (E : PlaneMatrix) (H c : ℝ) (m₀ N : ℕ) (δ T : ℝ) :
    Measurable (thinTailMaximum Y E H c m₀ N δ T) := by
  classical
  apply Measurable.iSup
  intro l
  by_cases hl : IsThinSequence E H c m₀ N δ l
  · simp only [ite_eq_left hl]
    have hm (k : List Λ) : Measurable (fun ω => (k.map (tailValue Y T · ω)).sum) := by
      induction k with
      | nil => exact measurable_const
      | cons z k ih => exact (measurable_tailValue Y hY T z).add ih
    exact (hm l).coe_nnreal_ennreal
  · simp only [ite_eq_right hl]
    exact measurable_const

end AhlbergHoffman.Strict.R415.P4
