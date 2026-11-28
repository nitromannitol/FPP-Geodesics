/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Core
import AhlbergHoffman.A2.PartE.Route.EventsFinal
import AhlbergHoffman.A2.PartE.Route.ShortFacts

/-!
# The events `Ω_0`, `Ω_*`, `Ω_**` and the gap direction

The event `Ω_**` with the properties the contour argument uses at a fixed `ω` is `IsContourEvent`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- **The event `Ω_**`.** Assume A2, let `J = (a, b)` be a component of `𝒮 \ D` with canonical families `G_{-a}`, `G_a`, `G_b`, variation data `D` (`IsVarParam`) and contour graphs `𝒢` (`IsContourGraph`). Then there is a Borel, translation-invariant event `Ω` of probability one at every point of which the configuration is metric, `G_{-a}`, `G_a`, `G_b` are coalescing families at `ω` (`IsFamilyAt`), the variation path holds, `b` and the reparametrizations `r_z` are covariant (`r_z(0) = 0`, `r_z(𝔏(ω)) = 𝔏(θ_z ω)`, `r_z` monotone, `r_z(K(ω)) = K(θ_z ω)`, `r_z(𝒟(ω)) = 𝒟(θ_z ω)`), the graph rays are tight and covariant, and the divergence of the canonical rays holds (`IsContourEvent`). The argument: intersect the full events of the canonical-family theorem for `-a`, `a`, `b` (the three clauses of `IsCoalescingFamily`), the covariance part of the parametrization lemma (the covariance of `K` and `𝒟` follows from that of `b` and `r_z`), the interior-graph proposition and the divergence lemma (`ae_canonicalDiverge`) over the countably many shifts and take the translation-invariant Borel kernel (`PartD.exists_invariant_measurableSet_of_ae`). -/
theorem exists_isContourEvent (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) :
    ∃ Ω : Set Config, IsContourEvent P Gm Ga Gb D G Ω := by
  exact exists_isContourEvent_route P hP hab hGm hGa hGb hD hG

/-- **The direction `u_J`.** Assume A2 and let `μ` be the shape norm. For every component `J = (a, b)` of `𝒮 \ D` there is `u = p_J / |p_J|` with `p_J ∈ ∂B` exposing every supporting functional strictly between `a` and `b` (`IsGapDirection μ a b u`). The argument: `J ⊆ int I_{p_J}` for a corner `p_J` (`PartA.exists_corner_of_isGap`). -/
theorem exists_isGapDirection (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    ∃ u : Plane, IsGapDirection μ a b u := by
  exact exists_isGapDirection_of_gap P hP hab hμ

end AhlbergHoffman.A2.PartE
