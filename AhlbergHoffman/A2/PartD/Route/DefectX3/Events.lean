/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.PartC.LinesAux.Calibration.Busemann

/-! # The exact finite-walk events -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- Eligible heavy last edges of finite geodesics. -/
def defectEligible (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (t δ : ℝ) (v y : ℤ × ℤ) (n : ℕ)
    (e : Edge) : Set Config :=
  {ω | PartB.IsBoxEdge (2 * n) e ∧ t < (ω e : ℝ) ∧ ∃ (w : ℤ × ℤ) (p : grid.Walk v w),
    IsGeodesic ω p ∧ 1 ≤ p.length ∧ p.getVert 1 = y ∧
    s(p.getVert (p.length - 1), w) = (e : Sym2 (ℤ × ℤ)) ∧
    (passageTime ω v w : ℝ) - R418.familyBusemann G ω v w < δ}

/-- Eligible edges form a Borel event by countable walk quantifiers. -/
theorem measurableSet_defectEligible {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (t δ : ℝ) (v y : ℤ × ℤ) (n : ℕ) (e : Edge) :
    MeasurableSet (defectEligible G t δ v y n e) := by
  unfold defectEligible
  refine (PartB.Transfer.measurableSet_const_pred _).inter ?_
  refine (measurableSet_lt measurable_const ((measurable_pi_apply e).coe_nnreal_real)).inter ?_
  apply PartB.Transfer.measurableSet_some
  intro w
  apply PartB.Transfer.measurableSet_some
  intro p
  refine (PartB.Transfer.measurableSet_isGeodesic measurable_id p).inter ?_
  refine (PartB.Transfer.measurableSet_const_pred _).inter ?_
  refine (PartB.Transfer.measurableSet_const_pred _).inter ?_
  refine (PartB.Transfer.measurableSet_const_pred _).inter ?_
  exact measurableSet_lt ((Shape.measurable_passageTime_real v w).sub
    (PartC.Calibration.measurable_familyBusemann hG v w)) measurable_const

end AhlbergHoffman.A2.PartD
