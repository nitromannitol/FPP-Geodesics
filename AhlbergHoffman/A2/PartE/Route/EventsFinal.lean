/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.EventsOfGap
public import AhlbergHoffman.A2.PartE.Route.CovK
public import AhlbergHoffman.A2.PartE.Route.CovD

/-!
# The event `Ω_**`

Proof of `exists_isContourEvent` (`Obligations/Events.lean`): `exists_isContourEvent_route_of_cov` (`Route/EventsOfGap.lean`) with the covariance of `K` and
`𝒟` supplied by `covK_ae_nodes_covariant_forall` and `covD_ae_goodTimes_covariant_forall`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux

theorem exists_isContourEvent_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) :
    ∃ Ω : Set Config, IsContourEvent P Gm Ga Gb D G Ω :=
  exists_isContourEvent_route_of_cov P hP hab hGm hGa hGb hD hG
    (covK_ae_nodes_covariant_forall P hP hGa.1 hGb.1 hD)
    (covD_ae_goodTimes_covariant_forall hP.ergodic.1 hD)

end AhlbergHoffman.A2.PartE
