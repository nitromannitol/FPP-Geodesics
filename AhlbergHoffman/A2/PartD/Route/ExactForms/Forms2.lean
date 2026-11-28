/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Infra.LabelVersion

public import AhlbergHoffman.A2.PartD.Route.GapMass
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.FOmegaProps.Main
public import AhlbergHoffman.A2.PartD.Route.Psi.Bracketing.Geometry
public import AhlbergHoffman.A2.PartD.Route.CodedRays
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Ends.Main
public import AhlbergHoffman.A2.PartD.Route.NonAffine.SlopeLaw.MeanSlope
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Means.EdgeMean
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Means.EdgeMeanSub
public import AhlbergHoffman.A2.PartD.Route.NonAffineTail
public import AhlbergHoffman.A2.PartD.Route.CylinderMax
public import AhlbergHoffman.A2.PartD.Route.EmpiricalMixture

/-!
# Exact forms from the conditional variants

The exact statements of the function `F_ω`, the first two coded ccw-isolated rays, the order of the limit
graph, the mean slope of the limit, the limit of the test functions and the bracketing rays are proved from the
conditional variants. The two sandwich statements keep the concentration limit `hconc` (the output of the chain of
weak-limit statements) as their only extra hypothesis (`measure_le_flowLimit_sandwich_of_conc`,
`measure_flowLabel_interval_eq_one_of_conc`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

variable {Ωs : Set Config}

/-- Two good rays of `𝒪_J(0)` strictly on either side of a ray of `𝒪_J(0)`, and their order in the cut order. -/
private theorem asm3_ae_two_good {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) :
    ∀ᵐ ω ∂P, ∃ (g₁ g₂ : ℕ → ℤ × ℤ) (k₁ k₂ : ℕ), IsGoodRay (Gm ω 0) ω 0 k₁ g₁ ∧
      IsGoodRay (Gm ω 0) ω 0 k₂ g₂ ∧ EndsCCW (Ga ω 0) g₁ (Gb ω 0) ∧ EndsCCW (Ga ω 0) g₂ (Gb ω 0) ∧
        EndsLT (Gm ω 0) g₁ g₂ := by
  obtain ⟨gmax, -, hgmax⟩ := exists_measurable_cylMax_proof P hP hGm
  filter_upwards [ae_exists_code_bracket P hP hab hGa hGb hGm gmax hgmax, hgmax, hne,
    ae_endsCCW_neg_left_gap P hP hab hGa hGb hGm] with ω hbr hmax hn hord
  obtain ⟨h, hh, hJh⟩ := hn 0
  obtain ⟨⟨Qp, -, hnp, hep, hJp, hHp⟩, ⟨Qm, -, hnm, hem, hJm, hmH⟩⟩ := hbr 0 h hh hJh
  have h12 : EndsCCW (Ga ω 0) (gmax 0 Qm ω) (gmax 0 Qp ω) := PartA.endsCCW_trans hmH hHp
  have h2B : EndsCCW (gmax 0 Qm ω) (gmax 0 Qp ω) (Gb ω 0) :=
    PartB.Transfer.endsCCW_trans_at_cut h12 hJp
  have h1B : EndsCCW (Gm ω 0) (gmax 0 Qm ω) (Gb ω 0) :=
    (endsCCW_cut_of_between (hord 0) hJm).2
  refine ⟨gmax 0 Qm ω, gmax 0 Qp ω, Qm.length, Qp.length,
    isGoodRay_of_isMax hem (hmax 0 Qm hnm hem).1 (hmax 0 Qm hnm hem).2,
    isGoodRay_of_isMax hep (hmax 0 Qp hnp hep).1 (hmax 0 Qp hnp hep).2, hJm, hJp,
    Or.inr (PartC.endsCCW_interval_split h1B h2B).1⟩

/-- **The function `F_ω`**: under A2 with `𝒪_J` almost surely nonempty at
every root, let `gmax` be the Borel cylinder maxima and `κ` a covariant kernel carrying `StabGood`.
Then `F_ω = fOmegaVersion κ gmax …` takes values in `[0, 1]`, is Borel in `(ω, h)`, and almost surely is
covariant (`F_{θ_z ω}(h) = F_ω(h + z)` for rays `h`), tail-invariant (equal on coalescing rays), nondecreasing
in the cut order on rays of `𝒪_J` (at any roots), and equal to `Φ_ω(u, g)` on `k`-good rays `g ∈ 𝒪_J(u)`.
Argument: a countable infimum of Borel functions restricted to Borel events (Borel end order, Borel cylinder maxima,
measurability of the kernel); the infimum is over a nonempty set by the strict bracketing of every `h ∈ 𝒪_J(x)` by two coded
ccw-isolated rays of `𝒪_J(x)` (inward cofinality, and `𝒪_J(x)` infinite by the dichotomy for gaps; cut order versus the
order of `𝒪_J`); monotonicity of `Φ_ω` across roots from `StabGood` integrated against `κ(ω)`; covariance from that of `κ`,
of `gmax` (`g_{v,Q}(θ_z ω) = g_{v+z,Q+z}(ω) - z`) and of `Ga, Gb, Gm`. -/
theorem fOmegaVersion_properties (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (hgm : ∀ v Q k, Measurable fun ω => gmax v Q ω k)
    (hgmax : ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω))
    (κ : Kernel Config FlowSpace) [IsMarkovKernel κ]
    (hκcov : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, κ (latticeShift z ω) = (κ ω).map (flowShift z))
    (hκgood : ∀ᵐ ω ∂P, ∀ᵐ φ ∂(κ ω), StabGood Gm (ω, φ)) :
    (∀ ω h, fOmegaVersion κ gmax Ga Gb Gm ω h ∈ Icc (0 : ℝ) 1) ∧
      Measurable (fun p : Config × (ℕ → ℤ × ℤ) => fOmegaVersion κ gmax Ga Gb Gm p.1 p.2) ∧
      (∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (h : ℕ → ℤ × ℤ), h ∈ rays (latticeShift z ω) (h 0) →
        fOmegaVersion κ gmax Ga Gb Gm (latticeShift z ω) h = fOmegaVersion κ gmax Ga Gb Gm ω (fun k => h k + z)) ∧
      (∀ᵐ ω ∂P, ∀ h h' : ℕ → ℤ × ℤ, h ∈ rays ω (h 0) → h' ∈ rays ω (h' 0) → Coalesce h h' →
        fOmegaVersion κ gmax Ga Gb Gm ω h = fOmegaVersion κ gmax Ga Gb Gm ω h') ∧
      (∀ᵐ ω ∂P, ∀ (x x' : ℤ × ℤ) (h h' : ℕ → ℤ × ℤ), h ∈ rays ω x → EndsCCW (Ga ω x) h (Gb ω x) →
        h' ∈ rays ω x' → EndsCCW (Ga ω x') h' (Gb ω x') → EndsLE (Gm ω 0) h h' →
          fOmegaVersion κ gmax Ga Gb Gm ω h ≤ fOmegaVersion κ gmax Ga Gb Gm ω h') ∧
      (∀ᵐ ω ∂P, ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k → IsGoodRay (Gm ω u) ω u k g →
        EndsCCW (Ga ω u) g (Gb ω u) → fOmegaVersion κ gmax Ga Gb Gm ω g = phiMeanVersion κ ω u g) := by
  exact fOmegaVersion_properties_of (@ae_exists_code_bracket) P hP hab hGa hGb hGm gmax hgm hgmax κ hκcov hκgood

/-- **The first two coded ccw-isolated rays**: under A2 with `𝒪_J` almost surely
nonempty, there are Borel `a_0, b_0 : Ω → (ℕ → ℤ²)` and `K_* : Ω → ℕ` such that almost surely `a_0(ω), b_0(ω)`
are rays of `𝒪_J(0)` with `end(a_0) ≺ end(b_0)` in the cut order, and both are `k`-good for every `k ≥ max(1, K_*(ω))`.
Argument: `a_0, b_0` are the first two (in a fixed enumeration of the countable code set `(0, Q)`) coded
rays `g_{0,Q}(ω) ∈ 𝒪_J(0)` with distinct ends (they exist by the strict bracketing of `F_ω` and `𝒪_J(0)`
infinite), `K_* = max(|Q₁|, |Q₂|)`; a `k`-good ray is `m`-good for `m ≥ k`; Borel by Borel ray-extendibility,
the Borel end order and the Borel cylinder maxima. -/
theorem exists_firstTwoCodedRays_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) :
    ∃ (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ),
      (∀ i, Measurable fun ω => a0 ω i) ∧ (∀ i, Measurable fun ω => b0 ω i) ∧ Measurable K0 ∧
      ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (a0 ω) (Gb ω 0) ∧ EndsCCW (Ga ω 0) (b0 ω) (Gb ω 0) ∧
        EndsLT (Gm ω 0) (a0 ω) (b0 ω) ∧
        ∀ k : ℕ, 1 ≤ k → K0 ω ≤ k →
          IsGoodRay (Gm ω 0) ω 0 k (a0 ω) ∧ IsGoodRay (Gm ω 0) ω 0 k (b0 ω) := by
  exact exists_firstTwoCodedRays_of P hP hGa hGb hGm (asm3_ae_two_good hP hab hGa hGb hGm hne)

/-- **Bracketing rays**: there are Borel rays `g_-(ω), g_+(ω)` and a
Borel depth `K_h(ω)` such that almost surely `G_a(0) ≺ g_- ≺ h(0) ≺ g_+ ≺ G_b(0)` in `𝒪_J(0)` and `g_±` are
`K_h`-good (ccw-isolated; Borel cylinder maxima, density and cofinality of ccw-isolated rays in `𝒪_J(0)`).
This needs `h(0)` to be neither the first nor the last end of `𝒪_J(0)` (density of
isolated rays on both sides, and cofinality). -/
theorem exists_borel_bracketing_rays_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) :
    ∃ (gm gp : Config → ℕ → ℤ × ℤ) (Kh : Config → ℕ), (∀ k, Measurable fun ω => gm ω k) ∧
      (∀ k, Measurable fun ω => gp ω k) ∧ Measurable Kh ∧
      ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (gm ω) (H ω 0) ∧ EndsCCW (H ω 0) (gp ω) (Gb ω 0) ∧
        IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gm ω) ∧ IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gp ω) := by
  exact exists_borel_bracketing_rays_of P hP hGa hGb hGm H hHm
    (ae_exists_goodRays_bracketing P hP hab hGa hGb hGm H hH)

/-- **Order of the limit graph**: `G_a(0; ω̃) ⪯ 𝒢̃(0) ⪯ G_b(0; ω̃)`
`Q^#`-almost surely (`𝒢^{(u)}(0) ∈ 𝒪_J(0; θ_u ω)` for all `u`, by coalescence and covariance of the canonical
families; the closed-set statement for weak limits applies to the closed sets `{𝒢̃(0)[0, k] ∈ 𝓘_k(ω̃)}`, `k ≥ 1`, with `ξ_k = (ω̃ ↦ (G_a, G_b)(0)[0, k])`). -/
theorem ae_endsIcc_of_mixtureLimit_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω))
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) :
    ∀ᵐ p ∂Q, EndsIcc (Ga p.1 0) (Gb p.1 0) (arrowPath p.2.2 0) := by
  exact ae_endsIcc_of_mixtureLimit_of P hP hab hGa hGb hGm H hHm hH L B hBm hBH S hS hqs hq (tendsto_empMixture_marginal_proof P hP H hHm B hBm L hL S hS hqs hq)
    φ hφ Q hmix

/-- **The mean slope of the limit**: `λ̄ := Q^#(R = b) ∈ [λ₁, λ₂]`
(convergence of the mean slope and telescoping give `E_{Q^#}[R(z)] = a(z) + λ̄ Δ_J(z)` with `λ̄ = lim λ_m` along the subsequence, since
`Δ_J(e_i) ≠ 0` for some `i`; and `R ∈ {a, b}` gives `E R(z) = a(z) + Q^#(R = b) Δ_J(z)`). -/
theorem measure_slope_eq_mem_Icc_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
    (l₁ l₂ : ℝ)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m)) (hSE : ∀ m, ∀ p ∈ S m, p.1 ∈ Es)
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) (hst : IsStationaryLaw P Q)
    (R : Config × CocycleSpace → Plane →L[ℝ] ℝ) (hRm : ∀ v, Measurable fun p => R p v)
    (hRab : ∀ᵐ p ∂Q, (R p = a ∧ arrowPath p.2.2 0 = Ga p.1 0) ∨ (R p = b ∧ arrowPath p.2.2 0 = Gb p.1 0)) (hRmean : ∀ z : ℤ × ℤ, ∫ p, R p (toPlane z) ∂Q = ∫ p, p.2.1 0 z ∂Q) :
    (Q {p | R p = b}).toReal ∈ Icc l₁ l₂ := by
  have hD127 := tendsto_integral_edge_mixture_proof P hP H hHm L B hBm hBH S hS hqs hq φ Q hmix
  have hD128 := tendsto_integral_edge_mixture_sub_proof P hP H hHm (fun m => L (φ m))
    (hL.comp hφ.tendsto_atTop) B hBm hBH Es hEs Lam hLam l₁ l₂ (fun ω hω => ⟨(hEΛ ω hω).1, (hEΛ ω hω).2.comp hφ.tendsto_atTop⟩) (fun m => S (φ m)) (fun m => hS _)
    (fun m => hSE _) hqs (fun m => hq _)
  exact measure_slope_eq_mem_Icc_proof_of P hab L B H Lam l₁ l₂ hHm hBm S hS
    (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m))
    (fun m => integrableOn_comp_fst_of_mem_Icc P hLam (hS m) (L m) fun p hp => (hEΛ p.1 (hSE m p hp)).1) φ Q hD127 hD128 hst R hRm hRab hRmean

/-- **The sandwich inequality**: in the setting of the flow-label statement (`ν_{L_m} ⇒ ν`,
`Ψ` with property (a)), with the bracketing data and `δ > 0`, `k ≥ 0`:
`P(E_* ∩ {K_h ≤ k}) ≤ ν(ω ∈ E_*, K_h ≤ k, Ψ ∈ J_δ)`. On `K_h ≤ k`, exact stabilization at `0` and the
cut-order monotonicity of cell masses give `φ_{L_m}(0, e⃗_k(g_-)) ≤ M_0^{L_m}[Γ⋆, end h] ≤ φ_{L_m}(0, e⃗_k(g_+))`; apply the
closed-set statement for weak limits to `ξ_br = (1_{E_*}, 1_{K_h ≤ k}, e⃗_k(g_-), e⃗_k(g_+))` and the closed set `F_sand`,
using the concentration claim for the limsup of the left side; under `ν` both `φ(0, e⃗_k(g_±))` equal `Ψ` a.s.
(property (a)). -/
theorem measure_le_flowLimit_sandwich_of_conc (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a)) (hΩs : IsOmegaStar P Gm Ωs)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ)
    (l₁ l₂ : ℝ)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (Ψ : Config × FlowSpace → ℝ)
    (hΨa : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ),
        IsGoodRay (Gm p.1 u) p.1 u k g → EndsCCW (Ga p.1 u) g (Gb p.1 u) → ∀ n, k ≤ n →
          ∀ e : DirEdge, e.1 = (g (n - 1), g n) → (p.2 u e : ℝ) = Ψ p)
    (gm gp : Config → ℕ → ℤ × ℤ) (hgm : ∀ k, Measurable fun ω => gm ω k)
    (hgp : ∀ k, Measurable fun ω => gp ω k) (Kh : Config → ℕ) (hKh : Measurable Kh)
    (hbr : ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (gm ω) (H ω 0) ∧ EndsCCW (H ω 0) (gp ω) (Gb ω 0) ∧
      IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gm ω) ∧ IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gp ω)) (hconc : ConcLimit P M Gm H B a b Es Lam l₁ l₂ ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P))) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    P (Es ∩ {ω | Kh ω ≤ k}) ≤ (ν : Measure (Config × FlowSpace))
      {p | p.1 ∈ Es ∧ Kh p.1 ≤ k ∧ Ψ p ∈
        Icc ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) - 2 * δ) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) + 2 * δ)} := by
  exact measure_le_flowLimit_sandwich_of P hP hGm hΩs M hM H hHm hH L hL B Es hEs Lam
    l₁ l₂ hEΛ νs hνs ν hν Ψ hΨa gm gp hgm hgp Kh hKh hbr
    (ae_endsCCW_neg_left_gap P hP hab hGa hGb hGm) hconc hδ k

/-- **The support of `μ_Ψ`**: if moreover `P(E_*) > 0` and
`Ψ` is independent of `ω` (property (b): the law of `(ω, Ψ)` is `P ⊗ μ_Ψ`), then
`μ_Ψ([c_a + λ₁ (c_b - c_a), c_a + λ₂ (c_b - c_a)]) = 1` (the sandwich inequality gives `P(E_* ∩ {K_h ≤ k}) μ_Ψ(J_δ) ≥
P(E_* ∩ {K_h ≤ k})`; let `k → ∞` then `δ ↓ 0`; `μ_Ψ` is a probability measure). -/
theorem measure_flowLabel_interval_eq_one_of_conc (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a)) (hΩs : IsOmegaStar P Gm Ωs)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ)
    (l₁ l₂ : ℝ)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (Ψ : Config × FlowSpace → ℝ) (hΨm : Measurable Ψ)
    (hΨa : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ),
        IsGoodRay (Gm p.1 u) p.1 u k g → EndsCCW (Ga p.1 u) g (Gb p.1 u) → ∀ n, k ≤ n →
          ∀ e : DirEdge, e.1 = (g (n - 1), g n) → (p.2 u e : ℝ) = Ψ p)
    (hΨb : (ν : Measure (Config × FlowSpace)).map (fun p => (p.1, Ψ p)) =
      P.prod ((ν : Measure (Config × FlowSpace)).map Ψ))
    (gm gp : Config → ℕ → ℤ × ℤ) (hgm : ∀ k, Measurable fun ω => gm ω k)
    (hgp : ∀ k, Measurable fun ω => gp ω k) (Kh : Config → ℕ) (hKh : Measurable Kh)
    (hbr : ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (gm ω) (H ω 0) ∧ EndsCCW (H ω 0) (gp ω) (Gb ω 0) ∧
      IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gm ω) ∧ IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gp ω)) (hconc : ConcLimit P M Gm H B a b Es Lam l₁ l₂ ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P))) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))) (hpos : 0 < P Es) :
    ((ν : Measure (Config × FlowSpace)).map Ψ)
      (Icc ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P))) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))) = 1 := by
  exact measure_flowLabel_interval_eq_one_of P hP hGm hΩs M hM H hHm hH L hL B Es hEs
    Lam l₁ l₂ hEΛ νs hνs ν hν Ψ hΨm hΨa hΨb gm gp hgm hgp Kh hKh hbr
    (ae_endsCCW_neg_left_gap P hP hab hGa hGb hGm) hconc hpos

theorem fOmega_properties_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (hgm : ∀ v Q k, Measurable fun ω => gmax v Q ω k)
    (hgmax : ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω))
    (κ : Kernel Config FlowSpace) [IsMarkovKernel κ]
    (hκcov : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, κ (latticeShift z ω) = (κ ω).map (flowShift z))
    (hκgood : ∀ᵐ ω ∂P, ∀ᵐ φ ∂(κ ω), StabGood Gm (ω, φ)) :
    ∃ F : Config → (ℕ → ℤ × ℤ) → ℝ, (∀ ω h, F ω h ∈ Icc (0 : ℝ) 1) ∧
      Measurable (fun p : Config × (ℕ → ℤ × ℤ) => F p.1 p.2) ∧
      (∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (h : ℕ → ℤ × ℤ), h ∈ rays ω x → EndsCCW (Ga ω x) h (Gb ω x) →
        ∃ hne : (fIndex κ gmax Ga Gb Gm ω h).Nonempty, F ω h = fOmega κ gmax Ga Gb Gm ω h hne) ∧
      (∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (h : ℕ → ℤ × ℤ), h ∈ rays (latticeShift z ω) (h 0) →
        F (latticeShift z ω) h = F ω (fun k => h k + z)) ∧
      (∀ᵐ ω ∂P, ∀ h h' : ℕ → ℤ × ℤ, h ∈ rays ω (h 0) → h' ∈ rays ω (h' 0) → Coalesce h h' →
        F ω h = F ω h') ∧
      (∀ᵐ ω ∂P, ∀ (x x' : ℤ × ℤ) (h h' : ℕ → ℤ × ℤ), h ∈ rays ω x → EndsCCW (Ga ω x) h (Gb ω x) →
        h' ∈ rays ω x' → EndsCCW (Ga ω x') h' (Gb ω x') → EndsLE (Gm ω 0) h h' → F ω h ≤ F ω h') ∧
      (∀ᵐ ω ∂P, ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k → IsGoodRay (Gm ω u) ω u k g →
        EndsCCW (Ga ω u) g (Gb ω u) → ∀ hd : ∀ᵐ φ ∂(κ ω), ∃ y, IsPsiLimit φ u g y,
          F ω g = phiMean κ ω u g hd) := by
  obtain ⟨h01, hm, hcov, htail, hmono, hmean⟩ :=
    fOmegaVersion_properties P hP hab hGa hGb hGm gmax hgm hgmax κ hκcov hκgood
  refine ⟨fOmegaVersion κ gmax Ga Gb Gm, h01, hm, ?_, hcov, htail, hmono, ?_⟩
  · filter_upwards [hgmax, hκgood,
      ae_exists_code_bracket P hP hab hGa hGb hGm gmax hgmax,
      ae_endsLE_iff_endsCCW_of_mem_gap_proof P hP hab hGa hGb hGm] with ω hmx hgood hbk horder
    have hd : ∀ (w : ℤ × ℤ) (Q : List (ℤ × ℤ)), 1 ≤ Q.length → (cyl ω w Q).Nonempty →
        Q ≠ pathPrefix (Gm ω w) Q.length →
        ∀ᵐ φ ∂(κ ω), ∃ y, IsPsiLimit φ w (gmax w Q ω) y := by
      intro w Q h1 h2 h3
      obtain ⟨hmem, hmax⟩ := hmx w Q h2 h3
      exact ae_exists_isPsiLimit_of_stabGood hgood h1 (isGoodRay_of_isMax h3 hmem hmax)
    intro x h hh hJh
    obtain ⟨⟨Q, h1, h2, h3, h4, h5⟩, -⟩ := hbk x h hh hJh
    have hle : EndsLE (Gm ω 0) h (gmax x Q ω) :=
      (horder x x h (gmax x Q ω) hh hJh (hmx x Q h2 h3).1.1 h4).2.2 (Or.inr h5)
    have hne' : (fIndex κ gmax Ga Gb Gm ω h).Nonempty :=
      ⟨_, x, Q, h1, h2, h3, h4, hle, hd x Q h1 h2 h3, rfl⟩
    exact ⟨hne', fOmegaVersion_eq_of_domain κ gmax Ga Gb Gm ω h hd hne'⟩
  · filter_upwards [hmean] with ω hω u k g hk hg hgJ hd
    exact hω u k g hk hg hgJ

end AhlbergHoffman.A2.PartD
