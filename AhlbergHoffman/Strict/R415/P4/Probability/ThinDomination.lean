/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.Separated
public import AhlbergHoffman.Strict.R415.P4.Probability.TailSums
public import AhlbergHoffman.Strict.R415.P4.Probability.LatticeNeighbors
import Mathlib.Tactic

/-! # Simultaneous domination of all selected thin tail sums

Pruning depends on the field,
while the single permutation and containing square remain deterministic.
-/

public noncomputable section

open MeasureTheory Set Matrix Finset
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

/-- This is a pointwise bound on the supremum, so selection may be arbitrary.
A different visiting order of the distinct sites is explicitly permitted. -/
theorem thinTailMaximum_le_collection_add_collision {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Submodule ℤ Plane) [DiscreteTopology Λ]
    (Y : Λ → Ω → ℝ≥0) (g : ThinGeometryData) (E : PlaneMatrix)
    (H c r₀ L R δ T : ℝ) (m₀ N : ℕ) (hT : 0 ≤ T) (ψ : Λ ≃ Λ)
    (hsize : ∀ z : Λ, InThinBox E H c N δ z → ‖(ψ z : Plane)‖ ≤ L)
    (hlong : ∀ z w : Λ, (∀ i, -H ≤ (E⁻¹ *ᵥ ((w : Plane)-z)) i) →
      R < ‖(w : Plane)-z‖ → (ψ w : Plane)-ψ z ∈ g.cone ∧
        ∀ i, r₀ < (ψ w : Plane) i-(ψ z : Plane) i) (ω : Ω) :
    thinTailMaximum Y E H c m₀ N δ T ω ≤ (m₀ : ℝ≥0∞)*
      ((collectionMaximum Λ (fun w => Y (ψ.symm w)) g.cone r₀ L 0 ω : ℝ≥0∞)+
        admissibleTailMaximum (collisionValue Y (latticeNeighbors Λ R))
          (fun l => latticeVisitLength 0 l ≤ c*(N+1 : ℕ)) T ω) := by
  classical
  unfold thinTailMaximum
  apply iSup_le
  intro l
  by_cases hl : IsThinSequence E H c m₀ N δ l
  · rw [ite_eq_left hl]
    obtain ⟨horder,hbox,hm,tour,htour,hcover⟩ := hl
    obtain ⟨S,hS,hsep,hprune⟩ := prune_tail_finset Y (latticeNeighbors Λ R)
      (latticeNeighbors_symm Λ R) l.toFinset hT ω
    have hfar : (S : Set Λ).Pairwise (fun z w => R < ‖(w : Plane)-z‖) := by
      intro z hz w hw hne
      by_contra! hnear
      exact hsep hz hw hne ((mem_latticeNeighbors Λ R z w).2 ⟨hne.symm,hnear⟩)
    have hG := separated_sum_le_collection Λ Y g E H r₀ L R ψ l horder
      (fun z hz => hsize z (hbox z hz)) hlong S hS hfar ω
    have hlist := list_sum_le_multiplicity l (tailValue Y T · ω) m₀ (by
      intro z
      simpa only [List.count_eq_countP, Bool.beq_eq_decide_eq] using hm z)
    have htotal : (l.map (tailValue Y T · ω)).sum ≤ (m₀ : ℝ≥0)*
        (collectionMaximum Λ (fun w => Y (ψ.symm w)) g.cone r₀ L 0 ω+
          ∑ z ∈ l.toFinset, tailValue (collisionValue Y (latticeNeighbors Λ R)) T z ω) :=
      hlist.trans (mul_le_mul_of_nonneg_left
        (hprune.trans (add_le_add hG le_rfl)) (zero_le (a := (m₀ : ℝ≥0))))
    have htotal' : ((l.map (tailValue Y T · ω)).sum : ℝ≥0∞) ≤ (m₀ : ℝ≥0∞)*
        ((collectionMaximum Λ (fun w => Y (ψ.symm w)) g.cone r₀ L 0 ω : ℝ≥0∞)+
          ((∑ z ∈ l.toFinset, tailValue (collisionValue Y (latticeNeighbors Λ R)) T z ω : ℝ≥0) : ℝ≥0∞)) := by
      exact_mod_cast htotal
    apply htotal'.trans (mul_le_mul' le_rfl (add_le_add le_rfl ?_))
    exact tail_sum_le_admissibleMaximum (collisionValue Y (latticeNeighbors Λ R))
      (fun l => latticeVisitLength 0 l ≤ c*(N+1 : ℕ)) T ω tour htour l.toFinset hcover
  · rw [ite_eq_right hl]
    exact zero_le

end AhlbergHoffman.Strict.R415.P4
