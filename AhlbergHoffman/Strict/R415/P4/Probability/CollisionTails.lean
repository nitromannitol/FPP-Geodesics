/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.CollisionIndependence
public import AhlbergHoffman.Strict.R415.P4.Probability.IntegratedFour
import Mathlib.Tactic

/-! # The integrated fourth-power collision estimate -/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

universe u

/-- A weak second-power tail for the independent original observations gives
an integrable fourth-power selected tail for their local collision field.
All constants are uniform in the law and in the selected lists. -/
theorem lattice_collision_tails
    (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {R c C : ℝ}
    (hR : 0 ≤ R) (hc : 0 ≤ c) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q],
      ∀ Y : Λ → Ω → ℝ≥0, (∀ z, Measurable (Y z)) →
      iIndepFun Y Q →
      (∀ z (t : ℝ), 1 ≤ t → Q {ω | t < (Y z ω : ℝ)} ≤ ENNReal.ofReal (C/t^2)) →
      ∀ (N : ℕ) (T : ℝ), 1 ≤ T →
        (∫⁻ ω, admissibleTailMaximum (collisionValue Y (latticeNeighbors Λ R))
          (fun l => latticeVisitLength 0 l ≤ c*(N+1 : ℕ)) T ω ∂Q) ≤
            ENNReal.ofReal (A*(N+1 : ℕ)/T) := by
  classical
  obtain ⟨q,col,hpartition⟩ := collision_independence_partition.{u} Λ hR
  let a : ℝ := (latticeNeighborOffsets Λ R).card*C^2
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  obtain ⟨A,hA,hbound⟩ := integrated_lattice_fourth_tails.{u} Λ q c hc a ha
  refine ⟨A,hA,fun {Ω} _ Q _ Y hY hind htail N T hT => ?_⟩
  apply hbound Q (collisionValue Y (latticeNeighbors Λ R))
    (measurable_collisionValue Y hY _) col (hpartition Q Y hY hind) ?_ N T hT
  intro t ht z
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h := measure_collision_gt_four Q Y hind (latticeNeighbors Λ R)
    (latticeNeighbors_no_self Λ R) z hC ht0 (fun w => htail w t ht)
  apply h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity)))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (latticeNeighbors_card_le Λ R z)) (sq_nonneg _)

end AhlbergHoffman.Strict.R415.P4
