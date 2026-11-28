/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.QuaternaryTree
public import AhlbergHoffman.A2.PartD.Route.TreeContinuum
public import AhlbergHoffman.A2.PartD.Route.EndpointFlowMass
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Convex
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Closed
public import AhlbergHoffman.A2.PartD.Route.FlowLaw
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurable
public import AhlbergHoffman.A2.PartD.Route.LimitSelection
public import AhlbergHoffman.A2.PartD.Route.LabelIndependence

/-!
# Exact forms of the quaternary-tree, positive-mass, squeeze, stationarity, weak-limit and independence statements

Short instantiations of the general statements, the order-convexity of cut-avoiding cylinders being supplied by
the corresponding lemma (`mem_cyl_of_endsLE_proof`, `isClosed_rootedInterval_proof`).
-/

@[expose] public section

open Filter Set MeasureTheory Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

variable {Ωs : Set Config}

/-- **Cross-root transfer, the quaternary prefix tree**: on the metric
event, let `E, L, U` be rays from `v` (in the application `G_{-a}(v), G_a(v), G_b(v)`) whose ends are in strict
counterclockwise order, and `Y` a nonempty set of rays from `v` with ends strictly between those of `L` and
`U` (in `𝒪_J(v)`) all of whose cylinders are uncountable. Then there are finite paths `T σ` from `v`,
indexed by quaternary words, such that every `Cyl_v(T σ)` lies in `𝒪_J(v)` and meets `Y`, every
`T (σ ++ [j])` properly extends `T σ`, and the four child cylinders are strictly ordered in the cut order at
`end(E)`: every ray of the `i`-th lies strictly before every ray of the `j`-th when `i < j` (order-convexity
of cut-avoiding cylinders). -/
theorem exists_quaternary_tree_proof {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ} {E L U : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω v) (hL : L ∈ rays ω v) (hU : U ∈ rays ω v) (hELU : EndsCCW E L U)
    {Y : Set (ℕ → ℤ × ℤ)} (hY : ∀ g ∈ Y, g ∈ rays ω v ∧ EndsCCW L g U) (hYne : Y.Nonempty)
    (hYk : ∀ h ∈ Y, ∀ m : ℕ, ¬ {g | g ∈ Y ∧ AgreeUpTo g h m}.Countable) :
    ∃ T : List (Fin 4) → List (ℤ × ℤ),
      (∀ σ, ∀ g ∈ cyl ω v (T σ), EndsCCW L g U) ∧ (∀ σ, (cyl ω v (T σ) ∩ Y).Nonempty) ∧
      (∀ σ j, T σ <+: T (σ ++ [j]) ∧ T σ ≠ T (σ ++ [j])) ∧
      ∀ σ (i j : Fin 4), i < j → ∀ g ∈ cyl ω v (T (σ ++ [i])), ∀ g' ∈ cyl ω v (T (σ ++ [j])),
        EndsCCW E g g' :=
  exists_quaternary_tree_of_convex hω hE hL hU hELU (fun _P hP _g₁ _g₂ _g h₁ h₂ hg l r => mem_cyl_of_endsLE_proof hω hE hP h₁ h₂ hg l r) hY hYne hYk

/-- **Cross-root transfer, limit rays at another root**: on the metric
event, let `T` be a quaternary tree of finite paths from `v` whose child cylinders are strictly ordered in the
cut order at `end(E)`, and let `H σ` be all-root coalescent families with `H σ v ∈ Cyl_v(T σ)`. If at a
root `u` there are rays `E_u` (with the end of `E`), `L_u`, `U_u` whose ends are in strict counterclockwise
order and every `H σ u` lies strictly between `L_u` and `U_u`, then `u` has at least `2^ℵ₀` rays: prefix
limits at `u` along the branches `α ∈ {0, 3}^ℕ` are pairwise distinct (rooted order induced by the global
order of ends, closed rooted intervals). -/
theorem continuum_le_card_rays_of_tree_proof {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ}
    {E : ℕ → ℤ × ℤ} {T : List (Fin 4) → List (ℤ × ℤ)}
    (hT : ∀ σ j, T σ <+: T (σ ++ [j]))
    (hord : ∀ σ (i j : Fin 4), i < j → ∀ g ∈ cyl ω v (T (σ ++ [i])),
      ∀ g' ∈ cyl ω v (T (σ ++ [j])), EndsCCW E g g')
    {H : List (Fin 4) → ℤ × ℤ → ℕ → ℤ × ℤ} (hH : ∀ σ, IsAllRootFamily ω (H σ))
    (hHv : ∀ σ, H σ v ∈ cyl ω v (T σ)) {u : ℤ × ℤ} {Eu Lu Uu : ℕ → ℤ × ℤ} (hEu : Eu ∈ rays ω u)
    (hLu : Lu ∈ rays ω u) (hUu : Uu ∈ rays ω u) (hEEu : Coalesce Eu E) (hEuLU : EndsCCW Eu Lu Uu)
    (hHu : ∀ σ, EndsCCW Lu (H σ u) Uu) :
    Cardinal.continuum ≤ Cardinal.mk (rays ω u) :=
  continuum_le_card_rays_of_tree_of_closed hω hT hord hH hHv hEu hLu hUu hEEu hEuLU hHu
    (fun _g₁ _g₂ h₁ h₂ h₁₂ hne => isClosed_rootedInterval_proof hω hEu h₁ h₂ h₁₂ hne)

/-- **Positive mass of a nonempty `𝒪_J(u)`**: on the metric
event, if `E, L, U` are rays from `u` with ends in strict counterclockwise order and some ray from `u` has its
end strictly between those of `L` and `U`, then the equal-splitting measure gives the rays strictly between
`L` and `U` positive mass (a cylinder around that ray past its forks with `E, L, U` lies there, by order-convexity,
and has mass at least `4^{-k}`). -/
theorem splitMeasure_gap_pos_proof {ω : Config} (hω : IsMetricConfig ω) {u : ℤ × ℤ}
    {m : ProbabilityMeasure (ℕ → ℤ × ℤ)} (hm : IsSplitMeasure ω u m) {E L U : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω u) (hL : L ∈ rays ω u) (hU : U ∈ rays ω u) (hELU : EndsCCW E L U)
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω u) (hLgU : EndsCCW L g U) :
    0 < m {g' | g' ∈ rays ω u ∧ EndsCCW L g' U} :=
  splitMeasure_gap_pos_of_convex hω (fun _v _E hE _Q hQ _g₁ _g₂ _g h₁ h₂ hg l r => mem_cyl_of_endsLE_proof hω hE hQ h₁ h₂ hg l r) hm hE hL hU hELU hg hLgU

/-- **The squeeze**: on the
metric event, let `E, L, U` be rays from `u` with ends in strict counterclockwise order whose `k`-step prefixes
are pairwise distinct (`k ≥ k_fork`), `m` an equal-splitting measure at `u`, and `g` a ray from `u` with end
strictly between those of `L` and `U`. If `g[0, k] = L[0, k]`, then
`0 ≤ M_u[Γ⋆, end(g)] - M_u[Γ⋆, end(L)] ≤ η_{L,k}`; if `g[0, k] = U[0, k]`, then
`0 ≤ M_u[Γ⋆, end(U)) - M_u[Γ⋆, end(g)] ≤ η_{U,k}`, with `η_{s,k} = M_u(Cyl_u(s[0, k]) \ {s})` (order-convexity
of the two cylinders). -/
theorem cutMass_squeeze_proof {ω : Config} (hω : IsMetricConfig ω) {u : ℤ × ℤ}
    {m : ProbabilityMeasure (ℕ → ℤ × ℤ)} {E L U : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω u) (hL : L ∈ rays ω u) (hU : U ∈ rays ω u) (hELU : EndsCCW E L U) {k : ℕ}
    (hk : pathPrefix E k ≠ pathPrefix L k ∧ pathPrefix L k ≠ pathPrefix U k ∧
      pathPrefix E k ≠ pathPrefix U k)
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω u) (hLgU : EndsCCW L g U) :
    (pathPrefix g k = pathPrefix L k →
        0 ≤ cutMass m ω u E g - cutMass m ω u E L ∧
          cutMass m ω u E g - cutMass m ω u E L ≤ ((m (cyl ω u (pathPrefix L k) \ {L}) : ℝ≥0) : ℝ)) ∧
      (pathPrefix g k = pathPrefix U k →
        0 ≤ cutMassLT m ω u E U - cutMass m ω u E g ∧
          cutMassLT m ω u E U - cutMass m ω u E g ≤ ((m (cyl ω u (pathPrefix U k) \ {U}) : ℝ≥0) : ℝ)) :=
  cutMass_squeeze_of_convex hω (fun _v _E hE _Q hQ _g₁ _g₂ _g h₁ h₂ hg l r => mem_cyl_of_endsLE_proof hω hE hQ h₁ h₂ hg l r) hE hL hU hELU hk hg hLgU

/-- **Stationarity, marginal and tightness of the flow laws**: under A2, for an
equal-splitting family `M` and a canonical cut family `Gm`, every `ν_N` has `Ω`-marginal `P` and is invariant
under the joint shifts `θ̃_z(ω, φ) = (θ_z ω, θ_z φ)` (by measurability and covariance of the flow, and the uniform law
of `U'` on `K_N`), and the family `(ν_N)_N` is tight (`P` is tight on the Polish `Ω`, `Y` is compact). -/
theorem flowLaw_stationary_tight_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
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
      IsTightMeasureSet {μ | ∃ N, μ = flowLaw P M Gm Ωs N (hflow N)} :=
  flowLaw_stationary_tight_of
    (fun P _ hP' M' hM' {_} {_} hGm' hΩs' N => ae_flowN_latticeShift_proof P hP' M' hM' hGm' hΩs' N) P hP M hM hGm hΩs hflow

/-- **Weak limits of the flow laws**: under A2, for an equal-splitting family `M` and a canonical cut family `Gm`,
any weak limit `ν` of the flow laws `ν_{L_m}` has `Ω`-marginal `P` and is invariant under the joint shifts `θ̃_z`.
Argument: every `ν_N` has these two properties, and `Prod.fst` and `(ω, φ) ↦ (θ_z ω, θ_z φ)` are continuous, so the
properties pass to weak limits. -/
theorem flowLimit_stationary_marginal_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν)) :
    (ν : Measure (Config × FlowSpace)).map Prod.fst = P ∧
      ∀ z : ℤ × ℤ, (ν : Measure (Config × FlowSpace)).map
        (fun p => (latticeShift z p.1, flowShift z p.2)) = (ν : Measure (Config × FlowSpace)) :=
  flowLimit_stationary_marginal_of (fun P _ hP' M' hM' {_} {_} hGm' hΩs' N => aemeasurable_flowN_proof P hP' M' hM' hGm' hΩs' N)
    (fun P _ hP' M' hM' {_} {_} hGm' hΩs' N => ae_flowN_latticeShift_proof P hP' M' hM' hGm' hΩs' N) P hP hGm hΩs M hM L νs hνs ν hν

/-- **A weakly convergent subsequence of flow laws**: along any `L`, a subsequence has
flow laws `ν_{L_{φ m}} ⇒ ν` (tightness of `(ν_N)`, Prokhorov's theorem; the laws are probability measures). -/
theorem exists_subseq_flowLaw_tendsto_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ}
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs) (L : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (νs : ℕ → ProbabilityMeasure (Config × FlowSpace)) (ν : ProbabilityMeasure (Config × FlowSpace)),
        (∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L (φ m)) h) ∧
          Tendsto νs atTop (𝓝 ν) :=
  by
  obtain ⟨hprob, -, -, htight⟩ := flowLaw_stationary_tight_proof P hP M hM hGm hΩs
    (aemeasurable_flowN_proof P hP M hM hGm hΩs)
  exact exists_subseq_flowLaw_tendsto_of P M (aemeasurable_flowN_proof P hP M hM hGm hΩs) hprob htight L

/-- **`Ψ` is independent of `ω`**: under A2, let `ν` be a weak limit of the
flow laws (so `ν` is stationary with `Ω`-marginal `P`) and `Ψ : Ω × Y → [0, 1]` Borel and `ν`-almost
surely invariant under every joint shift. Then the law of `(ω, Ψ)` under `ν` is `P ⊗ μ_Ψ`. Argument: for bounded
Borel `H, G`, invariance gives `E_ν[H(Ψ) G(ω)] = E_ν[H(Ψ) G(θ_z ω)]`; average over `z ∈ K_M` and let `M → ∞`:
the square ergodic theorem (`ae_tendsto_latticeSquareAverage_of_assumptionA2`, a.s. convergence of box
averages, hence `L¹` by dominated convergence for bounded `G`) gives `E_ν[H(Ψ) G(ω)] = E_ν[H(Ψ)] E_P[G]`. -/
theorem map_pair_flowLabel_eq_prod_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (Ψ : Config × FlowSpace → ℝ) (hΨm : Measurable Ψ)
    (hΨinv : ∀ z : ℤ × ℤ, (fun p => Ψ (latticeShift z p.1, flowShift z p.2)) =ᵐ[(ν : Measure (Config × FlowSpace))] Ψ) :
    (ν : Measure (Config × FlowSpace)).map (fun p => (p.1, Ψ p)) =
      P.prod ((ν : Measure (Config × FlowSpace)).map Ψ) :=
  by
  obtain ⟨-, hmarg, hstat, -⟩ := flowLaw_stationary_tight_proof P hP M hM hGm hΩs
    (aemeasurable_flowN_proof P hP M hM hGm hΩs)
  exact map_pair_flowLabel_eq_prod_of P hP M (aemeasurable_flowN_proof P hP M hM hGm hΩs) hmarg hstat L νs hνs ν hν Ψ hΨm hΨinv

end AhlbergHoffman.A2.PartD
