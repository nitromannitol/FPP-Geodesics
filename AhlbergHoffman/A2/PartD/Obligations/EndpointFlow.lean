/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.AssemblyCutCylinder
public import AhlbergHoffman.A2.PartD.Route.AssemblyE2
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Closed
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Convex
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Extremes
public import AhlbergHoffman.A2.PartD.Route.CutMassCovariant
public import AhlbergHoffman.A2.PartD.Route.CutMassMeasurable
public import AhlbergHoffman.A2.PartD.Route.EndpointFlowMass
public import AhlbergHoffman.A2.PartD.Route.MetricEventMeasurable
public import AhlbergHoffman.A2.PartD.Route.SplitFamily
public import AhlbergHoffman.A2.PartD.Route.Wrappers

/-!
# Equal-splitting measures and the endpoint-flow lemma

The equal-splitting measure `M_u` and the lemma on its cut masses. The cut order is taken at a ray `E` (in
the application `G_{-a}(v)`, the cut `Γ⋆ = end(G_{-a})`). Measures of sets of rays are evaluated
through the definitions `IsSplitMeasure`, `cutMass`, `cutMassLT` (`Core/Flow.lean`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- **The equal-splitting measure exists**: there is a family of probability measures
on paths which, at every configuration of the metric event and every root `u`, is the equal-splitting measure
`M_u^ω` (consistent cylinder masses on the compact zero-dimensional space `ℛ_u(ω)`; a construction by the
Ionescu-Tulcea or Carathéodory extension theorem). -/
theorem exists_splitFamily :
    ∃ M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ),
      ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u) := by
  exact exists_splitFamily_proof

/-- **The equal-splitting measure is unique**: two equal-splitting measures for the same configuration and root
are equal (both are carried by `ℛ_u(ω)`, and the cylinders `Cyl_u(P)` form a π-system generating its Borel σ-algebra). -/
theorem isSplitMeasure_unique {ω : Config} {u : ℤ × ℤ} {m m' : Measure (ℕ → ℤ × ℤ)}
    (hm : IsSplitMeasure ω u m) (hm' : IsSplitMeasure ω u m') : m = m' := by
  exact isSplitMeasure_unique_proof hm hm'

/-- **The metric event is Borel**: the configurations with positive weights,
finite passage-time balls and unique finite geodesics form a Borel set (countably many conditions on the
passage times of finite paths). -/
theorem measurableSet_isMetricConfig : MeasurableSet {ω : Config | IsMetricConfig ω} := by
  exact measurableSet_isMetricConfig_proof

/-- **Ray-extendibility is Borel**: for every root `v` and finite path
`P` from `v`, the event `Cyl_v(P) ≠ ∅` is Borel (by compactness, `P` extends to a ray iff it extends to finite
paths of every length all of whose segments are geodesics). -/
theorem measurableSet_cyl_nonempty (v : ℤ × ℤ) (P : List (ℤ × ℤ)) :
    MeasurableSet {ω : Config | (cyl ω v P).Nonempty} := by
  exact measurableSet_cyl_nonempty_proof v P

/-- **The cross-root end order is Borel**: for a Borel cut ray
`E(ω) = Gm ω 0`, the relation `end(g) ⪯ end(g')` of the cut order is a Borel set of triples `(ω, g, g')`
(coalescence and the last-visit exit order involve countably many coordinates). -/
theorem measurableSet_endsLE {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : ∀ x k, Measurable fun ω => Gm ω x k) :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | EndsLE (Gm p.1 0) p.2.1 p.2.2} := by
  exact measurableSet_endsLE_proof hGm

/-- **Joint measurability of `M_u[Γ⋆, end(g)]`**: if `M` is an
equal-splitting family on the metric event, the cut family `Gm` is Borel and `Ωs` is a Borel event inside the
metric event (in the application `Ω_*`), then `(ω, g) ↦ M_u^ω[Γ⋆, end(g)]`, set to `0` off `Ωs`, is Borel (cylinder
masses are Borel in `ω` by Borel ray-extendibility, so `ω ↦ M_u^ω` is a measurable kernel on the metric
event by the π–λ theorem; kernel integration of the Borel indicator of the end order). -/
theorem measurable_cutMass_indicator (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : ∀ x k, Measurable fun ω => Gm ω x k)
    {Ωs : Set Config} (hΩm : MeasurableSet Ωs) (hΩ : ∀ ω ∈ Ωs, IsMetricConfig ω) (u : ℤ × ℤ) :
    Measurable ({p : Config × (ℕ → ℤ × ℤ) | p.1 ∈ Ωs}.indicator
      fun p => cutMass (M p.1 u) p.1 u (Gm p.1 0) p.2) := by
  exact measurable_cutMass_indicator_proof M hM hGm hΩm hΩ u

/-- **Covariance of the cut masses**: under A2, for an equal-splitting family `M`
and a canonical cut family `Gm`, almost surely `M_u^{θ_z ω}[Γ⋆(θ_z ω), end(g)] = M_{u+z}^ω[Γ⋆(ω), end(g + z)]`
for every shift `z`, root `u` and ray `g` from `u` at `θ_z ω` (`ℛ_u(θ_z ω) = ℛ_{u+z}(ω) - z`, uniqueness of the
equal-splitting measure, covariance of `Gm`). -/
theorem ae_cutMass_latticeShift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r) :
    ∀ᵐ ω ∂P, ∀ (z u : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays (latticeShift z ω) u →
      cutMass (M (latticeShift z ω) u) (latticeShift z ω) u (Gm (latticeShift z ω) 0) g =
        cutMass (M ω (u + z)) ω (u + z) (Gm ω 0) (fun k => g k + z) := by
  exact ae_cutMass_latticeShift_proof P hP M hM hGm

/-- **Cut-avoiding cylinders are order-convex**: on the
metric event, for a ray `E` from `v` and a finite path `P` from `v` that is not the prefix of `E`, the cylinder
`Cyl_v(P)` is an interval of `(ℛ_v(ω), ⪯)`: a ray from `v` between two rays of the cylinder in the cut order at
`end(E)` lies in the cylinder (the wedge `W_v(g₁, g₂)` with exterior reference `E`, and stem prefix squeezing). -/
theorem mem_cyl_of_endsLE {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ} {E : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω v) {P : List (ℤ × ℤ)} (hP : P ≠ pathPrefix E P.length)
    {g₁ g₂ g : ℕ → ℤ × ℤ} (h₁ : g₁ ∈ cyl ω v P) (h₂ : g₂ ∈ cyl ω v P) (hg : g ∈ rays ω v)
    (h₁g : EndsLE E g₁ g) (hg₂ : EndsLE E g g₂) : g ∈ cyl ω v P := by
  exact mem_cyl_of_endsLE_proof hω hE hP h₁ h₂ hg h₁g hg₂

/-- **Extreme rays of a cut-avoiding cylinder**: on the metric
event, a nonempty cylinder `Cyl_v(P)` whose path `P` is not the prefix of the cut ray `E` has a `⪯`-maximum and
a `⪯`-minimum (the order is closed on the compact cylinder: it is decided at the fork vertex by the
counterclockwise order of the two edges and the edge toward `v`). -/
theorem exists_max_min_cyl {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ} {E : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω v) {P : List (ℤ × ℤ)} (hP : P ≠ pathPrefix E P.length)
    (hne : (cyl ω v P).Nonempty) :
    (∃ g ∈ cyl ω v P, ∀ g' ∈ cyl ω v P, EndsLE E g' g) ∧
      ∃ g ∈ cyl ω v P, ∀ g' ∈ cyl ω v P, EndsLE E g g' := by
  exact exists_max_min_cyl_proof hω hE hP hne

/-- **Rooted intervals are closed**: on the metric event, for
rays `g₁ ⪯ g₂` from `v` with `g₁ ≠ E`, the rooted interval `[g₁, g₂] = {g ∈ ℛ_v(ω) : g₁ ⪯ g ⪯ g₂}` is closed in
the topology of finite-prefix convergence (no prefix limit of rays of the interval wraps around the cut). -/
theorem isClosed_rootedInterval {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ} {E : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω v) {g₁ g₂ : ℕ → ℤ × ℤ} (h₁ : g₁ ∈ rays ω v) (h₂ : g₂ ∈ rays ω v)
    (h₁₂ : EndsLE E g₁ g₂) (hne : g₁ ≠ E) :
    IsClosed {g | g ∈ rays ω v ∧ EndsLE E g₁ g ∧ EndsLE E g g₂} := by
  exact isClosed_rootedInterval_proof hω hE h₁ h₂ h₁₂ hne

/-- **Positive mass of a nonempty `𝒪_J(u)`**: on the metric
event, if `E, L, U` are rays from `u` with ends in strict counterclockwise order and some ray from `u` has its
end strictly between those of `L` and `U`, then the equal-splitting measure gives the rays strictly between
`L` and `U` positive mass (a cylinder around that ray past its forks with `E, L, U` lies there, by order-convexity,
and has mass at least `4^{-k}`). -/
theorem splitMeasure_gap_pos {ω : Config} (hω : IsMetricConfig ω) {u : ℤ × ℤ}
    {m : ProbabilityMeasure (ℕ → ℤ × ℤ)} (hm : IsSplitMeasure ω u m) {E L U : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω u) (hL : L ∈ rays ω u) (hU : U ∈ rays ω u) (hELU : EndsCCW E L U)
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω u) (hLgU : EndsCCW L g U) :
    0 < m {g' | g' ∈ rays ω u ∧ EndsCCW L g' U} := by
  exact splitMeasure_gap_pos_proof hω hm hE hL hU hELU hg hLgU

/-- **The two-sided bracket**: on the metric event, if `E, L, U`
are rays from `u` with ends in strict counterclockwise order and `g` is a ray from `u` with end strictly between
those of `L` and `U`, then `M_u[Γ⋆, end(L)] ≤ M_u[Γ⋆, end(g)] ≤ M_u[Γ⋆, end(U))` for every probability measure
on paths (the cut order is transitive on rays). -/
theorem cutMass_bracket {ω : Config} (hω : IsMetricConfig ω) {u : ℤ × ℤ}
    (m : ProbabilityMeasure (ℕ → ℤ × ℤ)) {E L U : ℕ → ℤ × ℤ} (hE : E ∈ rays ω u) (hL : L ∈ rays ω u)
    (hU : U ∈ rays ω u) (hELU : EndsCCW E L U) {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω u)
    (hLgU : EndsCCW L g U) :
    cutMass m ω u E L ≤ cutMass m ω u E g ∧ cutMass m ω u E g ≤ cutMassLT m ω u E U := by
  exact cutMass_bracket_proof hω m hE hL hU hELU hg hLgU

/-- **`c_b - c_a = E[M_0(𝒪_J(0))] > 0`**: under A2, for a component
`J = (a, b)` of `𝒮 \ D` whose `𝒪_J` is almost surely nonempty at every root, canonical families `G_a, G_b`, the
canonical cut family `G_{-a}` and an equal-splitting family `M`,
`c_b - c_a = E[M_0[Γ⋆, G_b(0))] - E[M_0[Γ⋆, G_a(0)]] = E[M_0(𝒪_J(0))]`, and this is positive (by positive mass of a
nonempty `𝒪_J(u)`, the two-sided bracket and joint measurability). -/
theorem integral_cutMass_gap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) :
    (∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - ∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P =
        ∫ ω, ((M ω 0 {g | g ∈ rays ω 0 ∧ EndsCCW (Ga ω 0) g (Gb ω 0)} : ℝ≥0) : ℝ) ∂P ∧
      0 < ∫ ω, ((M ω 0 {g | g ∈ rays ω 0 ∧ EndsCCW (Ga ω 0) g (Gb ω 0)} : ℝ≥0) : ℝ) ∂P := by
  exact integral_cutMass_gap_proof P hP hab hGa hGb hGm hne M hM

/-- **The masses `η_{s,k}` decrease to `0`**: on the metric event, for an
equal-splitting measure at `u` and a ray `s` from `u`, the masses `η_k = M_u(Cyl_u(s[0, k]) \ {s})` decrease to
`0` (the cylinders decrease to `{s}`; countable additivity). -/
theorem tendsto_splitMeasure_cyl_diff {ω : Config} (_hω : IsMetricConfig ω) {u : ℤ × ℤ}
    {m : ProbabilityMeasure (ℕ → ℤ × ℤ)} (_hm : IsSplitMeasure ω u m) {s : ℕ → ℤ × ℤ}
    (hs : s ∈ rays ω u) :
    Antitone (fun k => m (cyl ω u (pathPrefix s k) \ {s})) ∧
      Tendsto (fun k => m (cyl ω u (pathPrefix s k) \ {s})) atTop (𝓝 0) := by
  exact tendsto_splitMeasure_cyl_diff_proof hs

/-- **The squeeze**: on the
metric event, let `E, L, U` be rays from `u` with ends in strict counterclockwise order whose `k`-step prefixes
are pairwise distinct (`k ≥ k_fork`), `m` an equal-splitting measure at `u`, and `g` a ray from `u` with end
strictly between those of `L` and `U`. If `g[0, k] = L[0, k]`, then
`0 ≤ M_u[Γ⋆, end(g)] - M_u[Γ⋆, end(L)] ≤ η_{L,k}`; if `g[0, k] = U[0, k]`, then
`0 ≤ M_u[Γ⋆, end(U)) - M_u[Γ⋆, end(g)] ≤ η_{U,k}`, with `η_{s,k} = M_u(Cyl_u(s[0, k]) \ {s})` (order-convexity
of the two cylinders). -/
theorem cutMass_squeeze {ω : Config} (hω : IsMetricConfig ω) {u : ℤ × ℤ}
    {m : ProbabilityMeasure (ℕ → ℤ × ℤ)} (_hm : IsSplitMeasure ω u m) {E L U : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω u) (hL : L ∈ rays ω u) (hU : U ∈ rays ω u) (hELU : EndsCCW E L U) {k : ℕ}
    (hk : pathPrefix E k ≠ pathPrefix L k ∧ pathPrefix L k ≠ pathPrefix U k ∧
      pathPrefix E k ≠ pathPrefix U k)
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω u) (hLgU : EndsCCW L g U) :
    (pathPrefix g k = pathPrefix L k →
        0 ≤ cutMass m ω u E g - cutMass m ω u E L ∧
          cutMass m ω u E g - cutMass m ω u E L ≤ ((m (cyl ω u (pathPrefix L k) \ {L}) : ℝ≥0) : ℝ)) ∧
      (pathPrefix g k = pathPrefix U k →
        0 ≤ cutMassLT m ω u E U - cutMass m ω u E g ∧
          cutMassLT m ω u E U - cutMass m ω u E g ≤ ((m (cyl ω u (pathPrefix U k) \ {U}) : ℝ≥0) : ℝ)) := by
  exact cutMass_squeeze_proof hω hE hL hU hELU hk hg hLgU

end AhlbergHoffman.A2.PartD
