/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSupporting
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSymmetric

/-!
# Proof of `AhlbergHoffman.A2.slopeSet_subset_isCompact_symmetric`

The statement is the same as that of `AhlbergHoffman/A2/Surface/Main/SlopeSetCompact.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Theorem A, preamble**. Under A2, the slope set `D` lies in `𝒮`, is compact,
and is invariant under the quarter turn and the reflection of the plane (hence under `D₄`). -/
theorem slopeSet_subset_isCompact_symmetric (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    slopeSet P ⊆ {r | IsSupporting μ r} ∧ IsCompact (slopeSet P) ∧
      ∀ r ∈ slopeSet P, (∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x)) ∧
        ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRefl x) :=
  by
  have hD := Prescribed.slopeSet_eq_extremeSlopes P hP μ hμ
  have hsym := isShapeNorm_symmetric P hP.symmetric hμ
  rw [hD]
  exact ⟨fun r hr => Prescribed.isSupporting_of_mem_extremeSlopes μ r hr,
    Prescribed.isCompact_extremeSlopes μ,
    fun r hr => Prescribed.extremeSlopes_symmetric μ hsym r hr⟩

end AhlbergHoffman.A2.Prescribed.Main
