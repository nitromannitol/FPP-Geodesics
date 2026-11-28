/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectX3.Events

/-!
# Positive-length finite witnesses for the defect argument

The exact event of eligible heavy last edges of finite geodesics is empty because it includes length zero.
This additional event requires only positive lengths; the definitions of the exact events are retained.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- Arbitrarily long low-defect geodesics with a fixed noncanonical first step. -/
def defectX3PositiveFailure (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (δ : ℝ) (v y : ℤ × ℤ) : Set Config :=
  {ω | G ω v 1 ≠ y ∧ ∀ N : ℕ, 1 ≤ N → ∃ (w : ℤ × ℤ) (p : grid.Walk v w), p.length = N ∧
    IsGeodesic ω p ∧ p.getVert 1 = y ∧ ∀ i ≤ N,
      (passageTime ω v (p.getVert i) : ℝ) - R418.familyBusemann G ω v (p.getVert i) ≤ δ / 2}

/-- Countable finite-walk quantifiers make the positive-length event Borel. -/
theorem defectX3_measurableSet_positiveFailure {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : Measurable G) (δ : ℝ) (v y : ℤ × ℤ) :
    MeasurableSet (defectX3PositiveFailure G δ v y) := by
  unfold defectX3PositiveFailure
  refine (PartB.Transfer.measurableSet_pred
    ((measurable_pi_apply 1).comp ((measurable_pi_apply v).comp hG)) (· ≠ y)).inter ?_
  apply PartB.Transfer.measurableSet_all
  intro N
  apply PartB.Transfer.measurableSet_imp (PartB.Transfer.measurableSet_const_pred _)
  apply PartB.Transfer.measurableSet_some
  intro w
  apply PartB.Transfer.measurableSet_some
  intro p
  refine (PartB.Transfer.measurableSet_const_pred _).inter ?_
  refine (PartB.Transfer.measurableSet_isGeodesic measurable_id p).inter ?_
  refine (PartB.Transfer.measurableSet_const_pred _).inter ?_
  apply PartB.Transfer.measurableSet_all
  intro i
  apply PartB.Transfer.measurableSet_imp (PartB.Transfer.measurableSet_const_pred _)
  exact measurableSet_le ((Shape.measurable_passageTime_real v (p.getVert i)).sub
    (PartC.Calibration.measurable_familyBusemann hG v (p.getVert i))) measurable_const

end AhlbergHoffman.A2.PartD
