/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.GapEmptiness
public import AhlbergHoffman.A2.PartE.Route.T2GraphTop
public import AhlbergHoffman.A2.PartE.Route.EventsFinal
public import AhlbergHoffman.A2.PartE.Route.RecordFinal

/-!
# The gap-emptiness theorem as stated

`Route.GapEmptiness` proves the emptiness of the complementary corner end intervals from the contour graphs, the event
`Ω_**` and the contradiction, taken as hypotheses. These are `exists_isContourGraph_route`
(`Route.T2GraphTop`), `exists_isContourEvent_route` (`Route.EventsFinal`) and `false_of_isContourEvent_route` (`Route.RecordFinal`), so the statement holds as stated:

* `gap_end_interval_empty_route`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- **Emptiness of every complementary corner end interval.** Assume A2. For a component `J = (a, b)` of `𝒮 \ D` and
canonical families `G_a`, `G_b` at its endpoints, almost surely no ray from any root `x` has its end strictly
counterclockwise between the ends of `G_a(x)` and `G_b(x)`: `P(𝒪_J = ∅) = 1`. The proof is by
contradiction: if `𝒪_J ≠ ∅` with positive probability (hence probability one), the variation
data of the parametrization lemma (`exists_isVarParam`), the contour graphs of the interior-graph proposition (`exists_isContourGraph`),
the divergence of the canonical rays (`ae_canonicalDiverge`) and the event `Ω_**` (`exists_isContourEvent`) exist,
`G_{-a}` is a canonical family (`-a ∈ D`: `D` is `D₄`-symmetric; `-a` is two
quarter turns of `a`, and `PartA.exists_labelSkeleton_canonical` gives the family), and `false_of_isContourEvent`
(the four steps on the crossing system) gives the contradiction. -/
theorem gap_end_interval_empty_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x) :=
  gap_end_interval_empty_route_of_inputs P hP hab hGa hGb
    (fun {_} hD => exists_isContourGraph_route P hP hab hGa hGb hD)
    (fun {_} hGm {_} hD {_} hG => exists_isContourEvent_route P hP hab hGm hGa hGb hD hG)
    (fun {_} hGm {_} hD {_} hG {_} hΩ =>
      false_of_isContourEvent_route P hP hab hGm hGa hGb hD hG hΩ)

end AhlbergHoffman.A2.PartE
