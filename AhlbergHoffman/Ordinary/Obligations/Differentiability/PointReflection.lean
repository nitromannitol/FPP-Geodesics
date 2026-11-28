/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.PointReflectionAuxGeometry

/-!
# Reflection and reversal of paths

Source: Part I, Section 5 (reflect the lattice through zero and reverse the path: cost and oriented displacement are preserved in law).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Reflection and reversal of paths** (Part I, Section 5). For i.i.d. weights, the probability that there is a path in the
symmetric region `{|x| ≤ X, |r| ≤ Y}` from `S` to `T` of defect `< -d` equals the probability of the same for paths from
`-T` to `-S`: the point reflection of the lattice and reversal preserve the cost, the oriented displacement and the law. -/
theorem measure_exists_isLPath_neg_eq (P : Measure Config) [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (m₀ a b X Y d : ℝ) (S T : Set (ℤ × ℤ)) :
    P {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 ∈ S ∧ z l ∈ T ∧
        (∀ k ≤ l, |((z k).1 : ℝ)| ≤ X ∧ |R413.rc b (z k)| ≤ Y) ∧
        R413.segCost ω z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - d} =
    P {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ -(z 0) ∈ T ∧ -(z l) ∈ S ∧
        (∀ k ≤ l, |((z k).1 : ℝ)| ≤ X ∧ |R413.rc b (z k)| ≤ Y) ∧
        R413.segCost ω z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - d} := by
  have hmp := measurePreserving_compEquiv hP.1 hP.2 PointReflectionAux.edgeNeg
  rw [← hmp.measure_preimage_equiv]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, mem_preimage, coe_compEquiv]
  exact (PointReflectionAux.exists_neg_iff ω m₀ a b X Y d S T).symm

end AhlbergHoffman.Ordinary
