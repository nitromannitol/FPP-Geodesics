/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.Statements.TranslationErgodic
public import AhlbergHoffman.A2.PartC.BracketAux.Shift
public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFaceWedges

/-! # Stationarity of shifted events -/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

open MeasureTheory

/-- The lattice shift as a measurable equivalence. -/
def expectationShift_equiv (x : ℤ × ℤ) : Config ≃ᵐ Config where
  toFun := latticeShift x
  invFun := latticeShift (-x)
  left_inv ω := by rw [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero]
  right_inv ω := by rw [latticeShift_latticeShift, neg_add_cancel, latticeShift_zero]
  measurable_toFun := measurable_latticeShift x
  measurable_invFun := measurable_latticeShift (-x)

theorem expectationShift_measure_preimage (P : Measure Config) (hP : AssumptionA2 P)
    (x : ℤ × ℤ) (S : Set Config) : P (latticeShift x ⁻¹' S) = P S :=
  MeasurePreserving.measure_preimage_equiv (f := expectationShift_equiv x) (hP.ergodic.1 x) S

theorem expectationShift_measure_iUnion_le (P : Measure Config) (hP : AssumptionA2 P)
    {ι : Type*} [Fintype ι] (y : ι → ℤ × ℤ) (S : Set Config) :
    P (⋃ i, latticeShift (y i) ⁻¹' S) ≤ (Fintype.card ι : ENNReal) * P S := by
  refine (measure_iUnion_fintype_le P _).trans ?_
  simp only [expectationShift_measure_preimage P hP, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rfl

end AhlbergHoffman.A2.PartC
