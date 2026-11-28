/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.FusionCollection
public import AhlbergHoffman.A2.PartE.Route.FusionApproximants

/-!
# The covariant fusion collection

`Route.FusionCollection` builds the covariant collection of lattice translates `x ↦ H_k(θ_z ω)(x − z) + z` from a
non-covariant collection `H` of capped fusion approximants, taken as a hypothesis. The approximants are given by
`exists_fusion_approximants_route` (`Route.FusionApproximants`), so the statement holds as stated:

* `exists_covariant_fusionCollection_route`: there is a collection `F` with `IsFusionCollection P Ga Gb F`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- The lattice translates of
the capped fusion approximants form a covariant fusion collection. -/
theorem exists_covariant_fusionCollection_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∃ F : Config → ℕ → Vertex → Ray, IsFusionCollection P Ga Gb F :=
  exists_covariant_fusionCollection_route_of_approximants P hP hGa hGb
    (exists_fusion_approximants_route P hP hGa hGb)

end AhlbergHoffman.A2.PartE
