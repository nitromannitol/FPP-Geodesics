/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms3.Psi
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms3.NonAffine
public import AhlbergHoffman.A2.PartD.Route.Psi.Collapse.Main
public import AhlbergHoffman.A2.PartD.Route.Psi.Collapse.PastForks
public import AhlbergHoffman.A2.PartD.Route.Psi.Support.SupportMean
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL2.Drift
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL1.BoundarySums
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL1.LinearRay

/-!
# Exact forms of the flow label, non-affinity, the deduction of `C = D` and the restricted drift
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- **The invariant flow label**: under A2, let `J = (a, b)` be
a component of `𝒮 \ D` whose `𝒪_J` is almost surely nonempty at every root, `G_a, G_b, G_{-a}` canonical families
(the cut `Γ⋆ = end(G_{-a})`), `M` an equal-splitting family, `Ω_*` an event for `G_{-a}` (`IsOmegaStar`) and
`ν_{L_m} ⇒ ν` weakly along `L_m → ∞` (the flow laws for `Ω_*`, as probability measures). Then `ν` is `ℤ²`-stationary with `Ω`-marginal `P`, and there is a Borel
`Ψ : Ω × Y → [0, 1]`, invariant `ν`-almost surely under the joint shifts, such that `ν`-almost surely:
(a) for every root `u`, every `k`-good ray `g ∈ 𝒪_J(u)` (cut ray `G_{-a}(u)`) and every `n ≥ k`,
`φ(u, e⃗_n(g)) = Ψ`; and for every ray `g ∈ 𝒪_J(u)` and every `n` with `g[0, n]` different from the `n`-step
prefixes of `G_{-a}(u), G_a(u), G_b(u)` (`n ≥ n_J(u, g)`), `φ(u, e⃗_n(g)) = Ψ`;
(b) `Ψ` is independent of `ω`: the law of `(ω, Ψ)` under `ν` is `P ⊗ μ_Ψ`;
(c) `μ_Ψ = ν(Ψ ∈ ·)` is carried by `[c_a, c_b]`, has mean `α_J ∈ (c_a, c_b)`, and has no atoms. -/
theorem exists_flowLabel_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν)) :
    ((ν : Measure (Config × FlowSpace)).map Prod.fst = P ∧
      ∀ z : ℤ × ℤ, (ν : Measure (Config × FlowSpace)).map (fun p => (latticeShift z p.1, flowShift z p.2)) =
        (ν : Measure (Config × FlowSpace))) ∧
    ∃ Ψ : Config × FlowSpace → ℝ, Measurable Ψ ∧ (∀ p, Ψ p ∈ Icc (0 : ℝ) 1) ∧
      (∀ z : ℤ × ℤ, (fun p => Ψ (latticeShift z p.1, flowShift z p.2)) =ᵐ[(ν : Measure (Config × FlowSpace))] Ψ) ∧
      (∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ),
        IsGoodRay (Gm p.1 u) p.1 u k g → EndsCCW (Ga p.1 u) g (Gb p.1 u) → ∀ n, k ≤ n →
          ∀ e : DirEdge, e.1 = (g (n - 1), g n) → (p.2 u e : ℝ) = Ψ p) ∧
      (∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays p.1 u →
        EndsCCW (Ga p.1 u) g (Gb p.1 u) → ∀ n : ℕ, pathPrefix g n ≠ pathPrefix (Gm p.1 u) n →
          pathPrefix g n ≠ pathPrefix (Ga p.1 u) n → pathPrefix g n ≠ pathPrefix (Gb p.1 u) n →
          ∀ e : DirEdge, e.1 = (g (n - 1), g n) → (p.2 u e : ℝ) = Ψ p) ∧
      (ν : Measure (Config × FlowSpace)).map (fun p => (p.1, Ψ p)) =
        P.prod ((ν : Measure (Config × FlowSpace)).map Ψ) ∧
      ((ν : Measure (Config × FlowSpace)).map Ψ)
          (Icc (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)
            (∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P))ᶜ = 0 ∧
      (∫ p, Ψ p ∂(ν : Measure (Config × FlowSpace))) ∈
        Ioo (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)
          (∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) ∧
      ∀ x : ℝ, ((ν : Measure (Config × FlowSpace)).map Ψ) {x} = 0 := exists_flowLabel_of @exists_flowLabel_of_collapse_proof @ae_flowLabel_past_forks_proof
    @flowLabel_support_mean_proof P hP hab hGa hGb hGm hne M hM hΩs L hL νs hνs ν hν

/-- **Non-affinity in a corner gap**: under A2, let
`J = (a, b)` be a component of `𝒮 \ D` with canonical families `G_a, G_b` whose `𝒪_J` is almost surely
nonempty at every root, and let `H` be a Borel selection of an all-root coalescent family in `𝒪_J`
(`H ω 0` strictly between `G_a(0)` and `G_b(0)`). Then for every deterministic sequence `L_m → ∞` the event
that the Busemann function `B` of `H(ω)` is affine along `L_m`,
`lim_m sup_{z ∈ K_{3 L_m}} |B(0, z) - a(z) - Λ (b - a)(z)| / L_m = 0` for some `Λ ∈ [0, 1]`, has
probability `0`. (A unique tight successor at every vertex is not needed as a hypothesis: on the metric
event it holds for every all-root coalescent family.) -/
theorem measure_affine_busemann_eq_zero_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0))
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    P {ω | ∃ Λ ∈ Icc (0 : ℝ) 1, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (H ω 0) B ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B 0 z - a (toPlane z) - Λ * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)} = 0 :=
  measure_affine_busemann_eq_zero_of_steps @exists_flowLabel_of_collapse_proof @ae_flowLabel_past_forks_proof
    @flowLabel_support_mean_proof P hP hab hGa hGb hne H hHm hH L hL

/-- **The deduction `C = D`**: under A2, if for a component
`J = (a, b)` of `𝒮 \ D` almost surely every ray of `𝒪_J` at every root is Busemann-linear to one supporting
functional `r` strictly between `a` and `b`, then almost surely `𝒪_J` is empty at every root. (Otherwise
`𝒪_J` is almost surely nonempty, by the dichotomy for gaps and the zero–one law; apply non-affinity in a
corner gap with `L_m = m` and `Λ ≡ λ_*` (by the affine form of the slope in a gap and of linear Busemann
functions) to the all-root coalescent family `H_1^{J,-}` of the fusion construction: the affine event has
probability one.) -/
theorem gap_empty_of_forall_busemannLinearTo_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (harb : SlopeCCW a r b)
    (hlin : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) →
      BusemannLinearTo ω g r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x) :=
  gap_empty_of_forall_busemannLinearTo_of_steps @exists_flowLabel_of_collapse_proof
    @ae_flowLabel_past_forks_proof @flowLabel_support_mean_proof P hP hab hGa hGb μ hμ hr harb hlin

/-- **Restricted drift**: almost surely, for every ray `g`
linear to `r` (in particular for the canonical rays `G(ω)(x)`, which are linear to `r`), the restricted Busemann
increments along the boundary are asymptotically linear: for every `ε > 0` there is `C` such that for all `j`,
eventually in `k`, `|T_H(p_0, g_k) - T_H(p_j, g_k) - r(jτ)| ≤ ε |j| + C`. This is `B_g^H(p_0, p_j) = r(jτ) + o(|j|)`
(stated without asserting existence of the limit, which is proved for `g = G` in the statement on restricted
rays); the argument combines the three preceding statements on the boundary with
`B_g(0, z) = r(z) + o(|z|)` (`0 ≤ T_H - T ≤ o(|j|)`, then take `k → ∞`). -/
theorem ae_restricted_drift_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) (t : ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, IsRay ω g → BusemannLinearTo ω g r → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ j : ℤ, ∀ᶠ k in atTop,
        |((passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t 0) (g k)).toReal -
            (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (g k)).toReal) -
          r (toPlane (j • tangent n))| ≤ ε * |(j : ℝ)| + C :=
  ae_restricted_drift_of P hP hμ hn hpos t (ae_boundary_sums_sublinear_proof P hP hn t)
    (ae_linear_ray_eventually_in_halfPlane_proof P hP hμ hpos (t + n))

end AhlbergHoffman.A2.PartD
