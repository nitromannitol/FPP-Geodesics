/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.ShortFacts
public import AhlbergHoffman.A2.PartE.Route.ContourEvent
public import AhlbergHoffman.A2.PartE.Route.ExcessTop

/-!
# Divergence of the canonical rays and the event `Ω_**` for a gap

The canonical family `G_{-a}` is supplied by `exists_isCanonicalFamily_neg`, and the excess hypothesis of the route
theorems by the divergence of the excess in the form `ae_excessPhi_eq_top_of_mem_excessEvent`, on the event `Ω_s = univ`.

* `ae_canonicalDiverge_of_gap`: the divergence of the canonical rays, almost surely.
* `exists_isContourEvent_route_of_cov`: the invariant Borel event `Ω_**` of probability one, given the almost sure
  covariance of `K` and `𝒟`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open AhlbergHoffman AhlbergHoffman.A2

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux

/-- Almost surely the canonical rays diverge at every root and every
interior parameter. -/
theorem ae_canonicalDiverge_of_gap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ω ∂P, CanonicalDiverge Ga Gb D ω := by
  obtain ⟨Gm, hGm⟩ := exists_isCanonicalFamily_neg P hP hab.1
  filter_upwards [ae_canonicalDiverge_of_excess P hP hab hGa hGb hGm hD
    (Filter.Eventually.of_forall fun ω => Set.mem_univ ω)
    (ae_excessPhi_eq_top_of_mem_excessEvent P hP hGa univ Gm Gb)] with ω hω
  exact hω.2.2.2

/-- The invariant Borel event `Ω_**` of probability one, given the almost sure covariance of
the parameter set `K` and of the good times `𝒟` under the reparametrizations (fields
`nodes_covariant`, `goodTimes_covariant` of `IsContourEvent`). -/
theorem exists_isContourEvent_route_of_cov (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Gm Ga Gb : Config → Vertex → Ray} (hGm : IsCanonicalFamily P Gm (-a))
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G)
    (hnodes : ∀ᵐ ω ∂P, ∀ z : Vertex,
      rParam D.L D.b ω z '' D.nodes ω = D.nodes (latticeShift z ω))
    (hgood : ∀ᵐ ω ∂P, ∀ z : Vertex,
      rParam D.L D.b ω z '' D.goodTimes ω = D.goodTimes (latticeShift z ω)) :
    ∃ Ω : Set Config, IsContourEvent P Gm Ga Gb D G Ω :=
  exists_isContourEvent_of_excess P hP hab hGa hGb hGm hD hG
    (ae_excessPhi_eq_top_of_mem_excessEvent P hP hGa univ Gm Gb) hnodes hgood

end AhlbergHoffman.A2.PartE
