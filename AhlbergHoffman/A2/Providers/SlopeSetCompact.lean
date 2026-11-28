/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeSymmetry
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.PartA

/-!
# Proof of `AhlbergHoffman.A2.slopeSet_subset_isCompact_symmetric`

From `PartA.isSupporting_of_isCanonicalFamily` (`D ⊆ 𝒮`), `PartA.isCompact_slopeSet` (compactness),
`PartA.exists_mem_slopeSet_planeRot` and `PartA.exists_mem_slopeSet_planeRefl` (symmetries).
-/

public section

open MeasureTheory

namespace AhlbergHoffman.A2.Providers.SlopeSetCompact

/-- **The slope set is compact and symmetric.** Under A2, the slope set `D` lies in `𝒮`, is compact,
and is invariant under the quarter turn and the reflection of the plane (hence under `D₄`). -/
theorem slopeSet_subset_isCompact_symmetric (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    slopeSet P ⊆ {r | IsSupporting μ r} ∧ IsCompact (slopeSet P) ∧
      ∀ r ∈ slopeSet P, (∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x)) ∧
        ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRefl x) :=
  by
    refine ⟨fun r hr => ?_, PartA.isCompact_slopeSet P hP, fun r hr =>
      ⟨PartA.exists_mem_slopeSet_planeRot P hP hr, PartA.exists_mem_slopeSet_planeRefl P hP hr⟩⟩
    obtain ⟨G, hG⟩ := hr
    exact PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hG

end AhlbergHoffman.A2.Providers.SlopeSetCompact
