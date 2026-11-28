/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.AssemblyCutCylinder
public import AhlbergHoffman.A2.PartD.Route.CellBlocks
public import AhlbergHoffman.A2.PartD.Route.CylinderMax
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurable
public import AhlbergHoffman.A2.PartD.Route.FlowStabilization
public import AhlbergHoffman.A2.PartD.Route.OmegaStar

/-!
# Random-offset cells, the flows `φ_N`, their laws `ν_N`, exact stabilization

Blocks `V_N(v; U_N)`, the flow `φ_N`, stationarity and tightness of the laws `ν_N`, `k`-good rays and the exact
stabilization identity. The flow is the definition `flowN` (`Core/Flow.lean`) for an event `Ω_*`
(`IsOmegaStar`), its law `flowLaw`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- **The random-offset blocks**: for `U ∈ K_N`, the block of `0` is `U + K_N`; blocks
partition `ℤ²` (the block of any `u` in the block of `v` is the block of `v`); and for `U_N ∼ Unif(K_N)`,
`P(V_N(u; U_N) ≠ V_N(v; U_N)) ≤ ‖u - v‖₁ / (2N + 1)`. -/
theorem cellBlock_facts (N : ℕ) :
    (∀ U ∈ boxFinset N, cellBlock N U 0 = (boxFinset N).image (U + ·)) ∧
      (∀ U v u : ℤ × ℤ, u ∈ cellBlock N U v → cellBlock N U u = cellBlock N U v) ∧
      ∀ u v : ℤ × ℤ, uniformBox N {U | cellBlock N U u ≠ cellBlock N U v} ≤
        ((|u.1 - v.1| + |u.2 - v.2|).toNat : ℝ≥0∞) / (2 * N + 1) := by
  exact cellBlock_facts_proof N

/-- **Existence of the event `Ω_*`**: under A2, for a canonical cut family `Gm`, there is an event
`Ω_*` for `Gm` (`IsOmegaStar`): intersect the metric event (Borel) with the almost sure events of the
coalescing family `Gm` (rays from every root, covariance, coalescence; Borel because `Gm` is measurable) and take
the intersection of all its lattice translates (countably many; `P` is shift invariant). -/
theorem exists_isOmegaStar (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r) :
    ∃ Ωs : Set Config, IsOmegaStar P Gm Ωs := by
  exact exists_isOmegaStar_proof P hP hGm

/-- **The flow is Borel**: under A2, for an equal-splitting family `M`, a canonical
cut family `Gm` and an event `Ω_*` for `Gm`, `(ω, U) ↦ (ω, φ_N(ω, U))` is almost everywhere measurable for
`P ⊗ Unif(K_N)`, the domain of the flow law `ν_N = flowLaw P M Gm Ωs N h` (`Ω_*` is Borel; on it `ℛ_v(ω; e⃗)` is a cylinder; off
the prefixes of the cut ray its sup is attained at the Borel cylinder maximum; on those prefixes it is a
countable supremum over the subcylinders branching off the cut ray). -/
theorem aemeasurable_flowN (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs) (N : ℕ) :
    AEMeasurable (fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs N p.1 p.2)) (P.prod (uniformBox N)) := by
  exact aemeasurable_flowN_proof P hP M hM hGm hΩs N

/-- **Covariance of the flow**: under A2, for an equal-splitting family `M`, a canonical
cut family `Gm` and an event `Ω_*` for `Gm`, almost surely, for every shift `z` and offset `U ∈ K_N`, writing
`U - z = U' + (2N + 1) q₀` with `U' ∈ K_N`, `φ_N(θ_z ω, U') = θ_z φ_N(ω, U)` (invariance of `Ω_*`; covariance of
the blocks, of the equal-splitting measures, and of the rays). -/
theorem ae_flowN_latticeShift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs) (N : ℕ) :
    ∀ᵐ ω ∂P, ∀ (z U U' q₀ : ℤ × ℤ), U ∈ boxFinset N → U' ∈ boxFinset N →
      U - z = U' + (2 * (N : ℤ) + 1) • q₀ →
      flowN M Gm Ωs N (latticeShift z ω) U' = flowShift z (flowN M Gm Ωs N ω U) := by
  exact ae_flowN_latticeShift_proof P hP M hM hGm hΩs N

/-- **Stationarity, marginal and tightness of the flow laws**: under A2, for an
equal-splitting family `M`, a canonical cut family `Gm` and an event `Ω_*` for `Gm`, every `ν_N` has `Ω`-marginal
`P` and is invariant under the joint shifts `θ̃_z(ω, φ) = (θ_z ω, θ_z φ)` (by measurability and covariance of the flow,
and the uniform law of `U'` on `K_N`), and the family `(ν_N)_N` is tight (`P` is tight on the Polish `Ω`, `Y` is compact).
The flow laws are taken on their domain `hflow`, the almost everywhere measurability of the flow maps. -/
theorem flowLaw_stationary_tight (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (hflow : ∀ N, AEMeasurable (fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs N p.1 p.2))
      (P.prod (uniformBox N))) :
    (∀ N, IsProbabilityMeasure (flowLaw P M Gm Ωs N (hflow N))) ∧
      (∀ N, (flowLaw P M Gm Ωs N (hflow N)).map Prod.fst = P) ∧
      (∀ N (z : ℤ × ℤ), (flowLaw P M Gm Ωs N (hflow N)).map (fun p => (latticeShift z p.1, flowShift z p.2)) =
        flowLaw P M Gm Ωs N (hflow N)) ∧
      IsTightMeasureSet {μ | ∃ N, μ = flowLaw P M Gm Ωs N (hflow N)} := by
  exact flowLaw_stationary_tight_proof P hP M hM hGm hΩs hflow

/-- **The Borel cylinder maxima `g_{v,P}`**: under A2, for a canonical cut family
`Gm`, there are maps `g_{v,P}(ω)`, Borel in `ω`, such that almost surely, for every root `v` and finite path `P`
from `v` that is not the prefix of `Gm ω v` and has `Cyl_v(P) ≠ ∅`, `g_{v,P}(ω)` is the `⪯`-maximum of
`Cyl_v(P)` (successive counterclockwise-most extendible child steps; Borel ray-extendibility and the existence of extreme rays). -/
theorem exists_measurable_cylMax (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r) :
    ∃ gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ,
      (∀ v Q k, Measurable fun ω => gmax v Q ω k) ∧
      ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
        Q ≠ pathPrefix (Gm ω v) Q.length →
        gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω) := by
  exact exists_measurable_cylMax_proof P hP hGm

/-- **Exact stabilization**: at a configuration `ω` of the metric
event that lies in the event `Ωs` of the flow, let `M` be equal-splitting at every root, `Gm ω v` and `Gm ω 0` rays
with the same end (the cut `Γ⋆`), and `g` a `k`-good ray from `v` for the cut ray `Gm ω v`. Then for every `n ≥ k`,
every `N` and every offset `U`, the flow on the directed edge `e⃗_n(g) = (g_{n-1}, g_n)` is
`φ_N(v, e⃗_n(g)) = M_v^N[Γ⋆, end(g)]` (`ℛ_v(ω; e⃗_n(g)) = Cyl_v(g[0, n])` by finite geodesic uniqueness, and `g` is
its `⪯`-maximum). The proof uses that the cut order `EndsLE E` depends on the cut ray `E` only through its end
(`Gm ω v` in `IsGoodRay`, `Gm ω 0` in `cellMass`: coalescing rays have the same last visits to large boxes) and is a
transitive total preorder on the rays of a metric configuration. -/
theorem flowN_eq_cellMass_of_isGoodRay {ω : Config} (hω : IsMetricConfig ω) {Ωs : Set Config} (hωs : ω ∈ Ωs)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)) (_hM : ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) {v : ℤ × ℤ} (_hEv : Gm ω v ∈ rays ω v) (_hE0 : Gm ω 0 ∈ rays ω 0)
    (hEc : Coalesce (Gm ω 0) (Gm ω v)) {k : ℕ} {g : ℕ → ℤ × ℤ} (hg : IsGoodRay (Gm ω v) ω v k g)
    (N : ℕ) (U : ℤ × ℤ) {n : ℕ} (hn : k ≤ n) (e : DirEdge) (he : e.1 = (g (n - 1), g n)) :
    (flowN M Gm Ωs N ω U v e : ℝ) = cellMass M (Gm ω 0) N ω U v g := by
  exact flowN_eq_cellMass_of_isGoodRay_proof hω hωs M Gm hEc hg N U hn e he

end AhlbergHoffman.A2.PartD
