/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Obligations.Variation
public import AhlbergHoffman.A2.PartE.Obligations.Excess
public import AhlbergHoffman.A2.PartE.Obligations.Graph
public import AhlbergHoffman.A2.PartE.Obligations.Events
public import AhlbergHoffman.A2.PartE.Obligations.Crossing
public import AhlbergHoffman.A2.PartE.Obligations.PocketExit
public import AhlbergHoffman.A2.PartE.Obligations.RecordReturn
import AhlbergHoffman.A2.PartE.Route.GapFinal
import AhlbergHoffman.A2.PartE.Route.RecordFinal

/-!
# Emptiness of every complementary corner end interval

The statement is per component `J = (a, b)`; the countably many components are combined elsewhere.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux

/-- **Emptiness of every complementary corner end interval.** Assume A2. For a component `J = (a, b)` of `𝒮 \ D` and
canonical families `G_a`, `G_b` at its endpoints, almost surely no ray from any root `x` has its end strictly
counterclockwise between the ends of `G_a(x)` and `G_b(x)`: `P(𝒪_J = ∅) = 1`. The proof is by
contradiction: if `𝒪_J ≠ ∅` with positive probability (hence probability one), the variation
data of the parametrization lemma (`exists_isVarParam`), the contour graphs of the interior-graph proposition (`exists_isContourGraph`),
the divergence of the canonical rays (`ae_canonicalDiverge`) and the event `Ω_**` (`exists_isContourEvent`) exist,
`G_{-a}` is a canonical family (`-a ∈ D`: `D` is `D₄`-symmetric; `-a` is two
quarter turns of `a`, and `PartA.exists_labelSkeleton_canonical` gives the family), and `false_of_isContourEvent`
(the four steps on the crossing system) gives the contradiction. -/
theorem gap_end_interval_empty (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x) := by
  exact gap_end_interval_empty_route P hP hab hGa hGb

/-- **The contradiction.** Assume A2,
let `J = (a, b)` be a component of `𝒮 \ D` with canonical families `G_{-a}`, `G_a`, `G_b`, and suppose given
variation data `D` (`IsVarParam`; it forces `𝒪_J ≠ ∅` almost surely), contour graphs `𝒢`
(`IsContourGraph`) and the event `Ω = Ω_**` (`IsContourEvent`). Then `False`. The
argument: with the shape norm `μ` (`exists_isShapeNorm_of_assumptionA2`) and `u = u_J` (`exists_isGapDirection`),
`(Σ_cross^+, S, P_+)` is a probability
space (`isProbabilityMeasure_plusMeasure`); the pocket-exit step gives `P_+(Σ_- ∪ Σ_+) = 1`
(`plusMeasure_compl_sigmaSet_union`) while the record-return step gives `P_+(Σ_σ) = 0` for both signs
(`plusMeasure_sigmaSet_eq_zero`). -/
theorem false_of_isContourEvent (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) :
    False := by
  exact false_of_isContourEvent_route P hP hab hGm hGa hGb hD hG hΩ

end AhlbergHoffman.A2.PartE
