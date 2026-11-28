/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.Core
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.LiminfLimsup
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.AssemblyCutCylinder
public import AhlbergHoffman.A2.PartD.Route.CodedRays
public import AhlbergHoffman.A2.PartD.Route.EmpiricalMixture
public import AhlbergHoffman.A2.PartD.Route.EmpiricalMixtureLimit
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms2
public import AhlbergHoffman.A2.PartD.Route.LabelIndependence
public import AhlbergHoffman.A2.PartD.Route.LimitSelection
public import AhlbergHoffman.A2.PartD.Route.LimitSelectionAux
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Concentration.Claim
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Concentration.Endpoint
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Concentration.Sandwich
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Endpoints.EtaStepMain
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Endpoints.SlopeOfLaw
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Fibers.Endpoints
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Means.EdgeMean
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Means.EdgeMeanSub
public import AhlbergHoffman.A2.PartD.Route.NonAffine.PhiK.MixtureWrappers
public import AhlbergHoffman.A2.PartD.Route.NonAffine.PhiK.PhiKLimit
public import AhlbergHoffman.A2.PartD.Route.NonAffine.PhiK.PhiKSqueeze
public import AhlbergHoffman.A2.PartD.Route.NonAffine.SlopeLaw.MixtureFlow
public import AhlbergHoffman.A2.PartD.Route.NonAffineBorel

/-!
# Non-affinity of the Busemann function in a corner gap

The proof of non-affinity (`CEqualsD.lean`) is split into steps: the affine event `E_aff`, the conditional
empirical cocycle mixtures `Q_m^#`, the concentration claim and the final sandwich. Notation: the cocycle `B` of
`H ω 0`, `Δ_J = b - a`, `c_a = E M_0[Γ⋆, G_a(0)]`, `c_b = E M_0[Γ⋆, G_b(0))`, `Γ⋆ = end(G_{-a})` (`Gm`). Cocycle/arrow
pairs live in `CocycleSpace`; the arrow field is the field of displacements `d x` (`arrowPath d x` is the path
`x, x + d x, …`, `A2/Core/Arrows.lean`). The mixtures `Q_m^#` (`empMixture`, `IsMixtureLimit`) and the conditional
means `λ_m` (`lamMean`) take their domains as arguments (`Core/NonAffine.lean`): the statements pass the
Borel `H`, `B`, `S_m`, the positive masses `q_m > 0` obtained from `q_m ≥ q_* > 0` as
`(ENNReal.ofReal_pos.2 hqs).trans_le (hq m)`, and for `λ_m` the integrability of `Λ` on `S_m` obtained from its
bounds on `E_*` (`integrableOn_comp_fst_of_mem_Icc`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-! ### Step 1: measurability of `B_h`, `Λ` and `E_aff` (lines 1151–1156) -/

/-- **The Busemann version is Borel**: for a Borel family `H`, the measurable
version `ω ↦ busemannVersion H ω x y` of the Busemann function `B_{h(ω)}(x, y)` is Borel (the passage times
`T(x, h_k(ω))` are Borel in `ω`; a `limsup` of Borel functions). -/
theorem measurable_busemannVersion (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (x y : ℤ × ℤ) :
    Measurable fun ω => busemannVersion H ω x y := by
  exact measurable_busemannVersion_proof H hHm x y

/-- **The Busemann version is the Busemann function**: if `H ω 0` is a ray, its Busemann function
exists and is `busemannVersion H ω` (`exists_isBusemann`, pathwise, and `busemannVersion_eq_of_isBusemann`). -/
theorem isBusemann_busemannVersion (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) {ω : Config}
    (hH : H ω 0 ∈ rays ω 0) : IsBusemann ω (H ω 0) (busemannVersion H ω) := by
  exact isBusemann_busemannVersion_proof H hH

/-- **The selection `Λ = affineLambda` is Borel.** -/
theorem measurable_affineLambda (a b : Plane →L[ℝ] ℝ) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (w₀ : ℤ × ℤ)
    (hΔ : 0 < (b - a) (toPlane w₀)) :
    Measurable (affineLambda a b H L w₀ hL hΔ) := by
  exact measurable_affineLambda_proof a b H hHm L hL w₀ hΔ

/-- **The affine event**: for `L_m → ∞` and `w₀ ∈ K_3` with
`Δ_J(w₀) > 0` (one of `±e₁, ±e₂` works as `a ≠ b`), the affine event is Borel, and on it the Busemann function of
`H ω 0` is `busemannVersion H ω`, `Λ(ω) = affineLambda ∈ [0, 1]` and the affine estimate holds with `Λ(ω)` (the
constant `Λ` of the event is determined by the values along `L_m w₀ ∈ K_{3 L_m}`: `Δ_J(w₀) > 0`). -/
theorem measurableSet_affineEvent (a b : Plane →L[ℝ] ℝ) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (w₀ : ℤ × ℤ)
    (hw₀ : w₀ ∈ boxFinset 3) (hΔ : 0 < (b - a) (toPlane w₀)) :
    MeasurableSet (affineEvent a b H L) ∧ ∀ ω ∈ affineEvent a b H L,
      IsBusemann ω (H ω 0) (busemannVersion H ω) ∧ affineLambda a b H L w₀ hL hΔ ω ∈ Icc (0 : ℝ) 1 ∧
        Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
          |busemannVersion H ω 0 z - a (toPlane z) - affineLambda a b H L w₀ hL hΔ ω * (b - a) (toPlane z)|) /
            (L m : ℝ)) atTop (𝓝 0) := by
  exact measurableSet_affineEvent_proof a b H hHm L hL w₀ hw₀ hΔ

/-! ### Step 2: the reduction (line 1156) -/

/-- **A weakly convergent subsequence of flow laws**: along any `L`, a subsequence has
flow laws `ν_{L_{φ m}} ⇒ ν` (tightness of `(ν_N)`, Prokhorov's theorem; the laws are probability measures). -/
theorem exists_subseq_flowLaw_tendsto (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ}
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs) (L : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (νs : ℕ → ProbabilityMeasure (Config × FlowSpace)) (ν : ProbabilityMeasure (Config × FlowSpace)),
        (∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L (φ m)) h) ∧
          Tendsto νs atTop (𝓝 ν) := by
  exact exists_subseq_flowLaw_tendsto_proof P hP hGm M hM hΩs L

/-- **Atomless measures on short intervals**: for an atomless probability measure `μ` on
`ℝ` and `c > 0` there is `η > 0` with `μ(I) ≤ 1/2` for every closed interval `I` of length `≤ η c` (the
distribution function is uniformly continuous: `lim_{η↓0} sup_{|I| ≤ η} μ(I) = 0`). -/
theorem exists_eta_measure_Icc_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x : ℝ, μ {x} = 0) {c : ℝ}
    (hc : 0 < c) : ∃ η : ℝ, 0 < η ∧ ∀ x y : ℝ, y - x ≤ η * c → μ (Icc x y) ≤ 1 / 2 := by
  exact exists_eta_measure_Icc_le_proof μ hμ hc

/-- **A window for `Λ`**: if `E` is a Borel event with `P(E) > 0` and
`Λ : Ω → [0, 1]` on `E` is Borel, then for every `η > 0` there are `0 ≤ λ₁ ≤ λ₂ ≤ 1` with `λ₂ - λ₁ ≤ η` and
`P(E ∩ {Λ ∈ [λ₁, λ₂]}) > 0` (partition `[0, 1]` into `⌈1/η⌉` closed intervals; subadditivity). -/
theorem exists_lambda_window (P : Measure Config) [IsProbabilityMeasure P] (E : Set Config)
    (_hE : MeasurableSet E) (hpos : 0 < P E) (Lam : Config → ℝ) (_hLam : Measurable Lam)
    (hΛ : ∀ ω ∈ E, Lam ω ∈ Icc (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ l₁ l₂ : ℝ, 0 ≤ l₁ ∧ l₁ ≤ l₂ ∧ l₂ ≤ 1 ∧ l₂ - l₁ ≤ η ∧ 0 < P (E ∩ Lam ⁻¹' Icc l₁ l₂) := by
  exact exists_lambda_window_proof P E hpos Lam hΛ hη

/-! ### Steps 3–4: the mixtures `Q_m^#` and their stationary limit (lines 1158–1170) -/

/-- **Compatible arrows**: pathwise, on the
metric event, for an all-root coalescent family `H` and the Busemann function `B` of `H 0`: `B` is an additive
dominated recovering cocycle, `H x 1` is a tight successor of `x` for every `x` (`B(x, H x 1) = ω_{x, H x 1}`:
`H x` and `H 0` coalesce), the arrows are compatible, `H (H x 1) = H x [1, ∞)` (two geodesic rays from one
root with the same end coincide by finite geodesic uniqueness), and `arrowPath (y ↦ H y 1 - y) x = H x`. -/
theorem isRecovering_of_isAllRootFamily {ω : Config} (hω : IsMetricConfig ω)
    {H : ℤ × ℤ → ℕ → ℤ × ℤ} (hH : IsAllRootFamily ω H) {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω (H 0) B) :
    IsCocycle B ∧ IsDominated ω B ∧ IsRecovering ω B ∧ (∀ x, IsTightSuccessor ω B x (H x 1)) ∧
      (∀ x k, H (H x 1) k = H x (k + 1)) ∧
      ∀ x, arrowPath (fun y => H y 1 - y) x = H x := by
  exact isRecovering_of_isAllRootFamily_proof hω hH hB

/-- **The mixture is a probability measure**: on its domain (`H`, `B`, `S ⊆ Ω × K_N` Borel,
`q = (P ⊗ Unif(K_N))(S) > 0`) `Q_N^#` is a probability measure (`empMixture_apply` with `A = univ`: every
summand has mass `q`, and `q ≤ 1` is finite, `prod_uniformBox_apply_le_one`). -/
theorem isProbabilityMeasure_empMixture (P : Measure Config) [IsProbabilityMeasure P]
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (N : ℕ) {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S)
    (hq : 0 < (P.prod (uniformBox N)) S) : IsProbabilityMeasure (empMixture P H hHm B hBm S hS N hq) := by
  exact isProbabilityMeasure_empMixture_proof P H hHm B hBm N hS hq

/-- **The `Ω`-marginals converge to `P`**: under A2, if `L_m → ∞` and
`(P ⊗ Unif(K_{L_m}))(S_m) ≥ q_* > 0` with Borel `S_m`, the `Ω`-marginals of `Q_{L_m}^#` converge setwise to `P`:
`|∫ G dQ_m^# - E G| ≤ q_*⁻¹ E_P |avg_{w ∈ K_{L_m}} G(θ_w ω) - E G| → 0` (stationarity in `U` and the
`L¹` form of the square ergodic theorem, `ae_tendsto_latticeSquareAverage_of_assumptionA2`, for `G = 1_B`). -/
theorem tendsto_empMixture_marginal (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBm : ∀ x y, Measurable fun ω => B ω x y) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (S : ℕ → Set (Config × (ℤ × ℤ)))
    (hS : ∀ m, MeasurableSet (S m)) {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) :
    ∀ B' : Set Config, MeasurableSet B' → Tendsto (fun m =>
      (empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m))) (Prod.fst ⁻¹' B')) atTop
      (𝓝 (P B')) := by
  exact tendsto_empMixture_marginal_proof P hP H hHm B hBm L hL S hS hqs hq

/-- **Tightness and a weak limit**: under A2,
with the data of the previous statement and the Busemann cocycle `B` of `H ω 0` a.s., some subsequence of `Q_{L_m}^#` converges
weakly to a probability measure `Q^#` on `Ω × 𝒞` (`|b^{(u)}(x, y)| ≤ T_{θ_u ω}(x, y)`, so the cocycle coordinates
are tight; `Ω` has the fixed marginal `P`; the arrow coordinates lie in a compact set `{±e₁, ±e₂}^{ℤ²}` a.s.;
Prokhorov). -/
theorem exists_mixtureLimit (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b) (_hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (_hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (_Es : Set Config)
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m)) {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : Measure (Config × CocycleSpace), IsProbabilityMeasure Q ∧
      IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q := by
  exact exists_mixtureLimit_proof P hP H hHm hH L B hBm hBH S hS hqs hq

/-- **Stationarity of the limit**: a weak limit `Q^#` of the mixtures is
`ℤ²`-stationary with `Ω`-marginal `P` (the marginal by convergence of the `Ω`-marginals and the marginal remark for weak limits; shifting `u ↦ u + z`
changes the average over `U + K_{L_m}` by `O(‖z‖₁ / L_m) → 0` in total variation, and the joint shift is
continuous). -/
theorem isStationaryLaw_of_mixtureLimit (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b) (_hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (_hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (_hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (_hEs : MeasurableSet Es) (Lam : Config → ℝ) (_hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (_hl : l₁ ≤ l₂)
    (_hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m)) (_hSE : ∀ m, ∀ p ∈ S m, p.1 ∈ Es)
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) :
    IsStationaryLaw P Q := by
  exact isStationaryLaw_of_mixtureLimit_proof P hP H hHm L hL B hBm S hS hqs hq φ hφ Q hmix

/-- **The limit carries a calibrated cocycle**: `Q^#` carries a dominated recovering
additive cocycle `b̃` calibrating the compatible geodesic graph `𝒢̃` (compatible arrows for the mixtures, which are
carried by the metric event; the conditions are closed on finite cylinders: `b̃(x, y) ≤` weights along every
finite path, additivity, `b̃(x, x + d x) = ω_{x, x + d x}`, and arrows adjacent; rays from tight
successors). -/
theorem isCalibratedGraphLaw_of_mixtureLimit (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b) (_hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (_hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (_hEs : MeasurableSet Es) (Lam : Config → ℝ) (_hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (_hl : l₁ ≤ l₂)
    (_hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m)) (_hSE : ∀ m, ∀ p ∈ S m, p.1 ∈ Es)
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (_hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) :
    IsCalibratedGraphLaw Q := by
  exact isCalibratedGraphLaw_of_mixtureLimit_proof P hP H hHm hH L B hBm hBH S hS hqs hq φ Q hmix

/-! ### Step 5: bracketing by `G_a(0)` and `G_b(0)` (line 1170) -/

/-- **Order of the limit graph**: `G_a(0; ω̃) ⪯ 𝒢̃(0) ⪯ G_b(0; ω̃)`
`Q^#`-almost surely (`𝒢^{(u)}(0) ∈ 𝒪_J(0; θ_u ω)` for all `u`, by coalescence and covariance of the canonical
families; the closed-set statement for weak limits applies to the closed sets `{𝒢̃(0)[0, k] ∈ 𝓘_k(ω̃)}`, `k ≥ 1`, with `ξ_k = (ω̃ ↦ (G_a, G_b)(0)[0, k])`). -/
theorem ae_endsIcc_of_mixtureLimit (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (_hEs : MeasurableSet Es) (Lam : Config → ℝ) (_hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (_hl : l₁ ≤ l₂)
    (_hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m)) (_hSE : ∀ m, ∀ p ∈ S m, p.1 ∈ Es)
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) :
    ∀ᵐ p ∂Q, EndsIcc (Ga p.1 0) (Gb p.1 0) (arrowPath p.2.2 0) := by
  exact ae_endsIcc_of_mixtureLimit_proof P hP hab hGa hGb hGm H hHm hH L hL B hBm hBH S hS hqs hq φ hφ Q hmix

/-! ### Step 6: the slope `R` of the limit cocycle (lines 1172–1174) -/

/-- **Independence of an invariant map from the weights**: on a stationary extension
of an ergodic `P`, an invariant Borel map `ρ : Ω → ℝ × ℝ` is independent of the `Config`-coordinate:
`Q(π⁻¹B ∩ ρ⁻¹T) = P(B) Q(ρ⁻¹T)` (`E[1_B(π w) f(ρ w)] = E[avg_{w' ∈ K_N} 1_B(θ_{w'} π w) f(ρ w)]`, then the
`L¹` square ergodic theorem). -/
theorem indep_of_invariant (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π) {ρ : Ω → ℝ × ℝ} (hρ : Measurable ρ)
    (hinv : ∀ z, ∀ᵐ w ∂Q, ρ (τ z w) = ρ w) (B' : Set Config) (T : Set (ℝ × ℝ))
    (hB' : MeasurableSet B') (hT : MeasurableSet T) :
    Q (π ⁻¹' B' ∩ ρ ⁻¹' T) = P B' * Q (ρ ⁻¹' T) := by
  exact indep_of_invariant_proof P hP hE hρ hinv B' T hB' hT

/-- **The slope of the limit cocycle**: for the stationary law `Q^#` carrying
the calibrated cocycle `b̃` there is a random linear functional `R`, Borel in each `R(v)`, `ℤ²`-invariant, with
`b̃(0, z) = R(z) + o(|z|)` `Q^#`-a.s., `E R(z) = E b̃(0, z)`, and `R` is independent of `ω̃` (the stationary cocycle slope theorem on the
stationary extension `(Ω × 𝒞, Q^#, θ, π_Ω)`, whose coordinate cocycle is covariant by construction; then
independence of an invariant map for `ρ = (R(e₁), R(e₂))`). -/
theorem exists_slope_of_stationaryLaw (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) (Q : Measure (Config × CocycleSpace)) [IsProbabilityMeasure Q]
    (hst : IsStationaryLaw P Q) (hcal : IsCalibratedGraphLaw Q) :
    ∃ R : Config × CocycleSpace → Plane →L[ℝ] ℝ, (∀ v, Measurable fun p => R p v) ∧
      (∀ z, ∀ᵐ p ∂Q, R (jointShift z p) = R p) ∧
      (∀ᵐ p ∂Q, Tendsto (fun z : ℤ × ℤ => |p.2.1 0 z - R p (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0)) ∧
      (∀ z : ℤ × ℤ, ∫ p, R p (toPlane z) ∂Q = ∫ p, p.2.1 0 z ∂Q) ∧
      ∀ (B' : Set Config) (T : Set (ℝ × ℝ)), MeasurableSet B' → MeasurableSet T →
        Q (Prod.fst ⁻¹' B' ∩ {p | slopeCoords (R p) ∈ T}) = P B' * Q {p | slopeCoords (R p) ∈ T} := by
  exact exists_slope_of_stationaryLaw_proof P hP Q hst hcal

/-- **Recovering corollary**: on a stationary extension, let `b` be a measurable covariant dominated recovering
additive cocycle, `d` a measurable covariant arrow field whose arrow paths are geodesic rays and select tight
successors, and suppose `b(0, z) = r(z) + o(|z|)` a.s. for a deterministic `r`. Then `r ∈ D` and `arrowPath (d w) x =
G_r(π w, x)` almost surely, for every canonical family `G_r` with slope `r`. -/
theorem ae_arrowPath_eq_canonical (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config} (hE : R418.IsStationaryExtension P Q τ π)
    {b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ} {d : Ω → ℤ × ℤ → ℤ × ℤ}
    (_hb : ∀ x y, Measurable fun w => b w x y) (hd : ∀ x, Measurable fun w => d w x)
    (_hbcov : ∀ᵐ w ∂Q, ∀ z x y, b (τ z w) x y = b w (x + z) (y + z))
    (hdcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hcoc : ∀ᵐ w ∂Q, IsCocycle (b w)) (hdom : ∀ᵐ w ∂Q, IsDominated (π w) (b w))
    (hrec : ∀ᵐ w ∂Q, IsRecovering (π w) (b w))
    (htight : ∀ᵐ w ∂Q, ∀ x, IsTightSuccessor (π w) (b w) x (x + d w x))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x) {r : Plane →L[ℝ] ℝ}
    (hr : ∀ᵐ w ∂Q, Tendsto (fun z : ℤ × ℤ => |b w 0 z - r (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0)) :
    r ∈ slopeSet P ∧ ∀ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P G r →
      ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x = G (π w) x := by
  exact ae_arrowPath_eq_canonical_proof P hP hE hd hdcov hcoc hdom hrec htight hgeo hr

/-- **Disintegration of the limit over its slope**: for the slope `R` of the limit cocycle
(independent of `ω̃`) and the order of the limit graph, `R ∈ {a, b}` `Q^#`-a.s., with `𝒢̃(0) = G_a(0)` on `{R = a}` and
`𝒢̃(0) = G_b(0)` on `{R = b}` (disintegrate over `R = r`, which preserves stationarity and the `Ω`-marginal
`P` by independence; the recovering corollary gives `r ∈ D`, `𝒢̃ = G_r`; `G_r(0) ∈ [G_a(0), G_b(0)]` forces `r ∈ [a, b] ∩ D = {a, b}`
by `IsGap` and the comparison of the order of ends with the order of slopes). -/
theorem ae_slope_eq_endpoints (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (_hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (Q : Measure (Config × CocycleSpace)) [IsProbabilityMeasure Q]
    (hst : IsStationaryLaw P Q) (hcal : IsCalibratedGraphLaw Q) (hbrk : ∀ᵐ p ∂Q, EndsIcc (Ga p.1 0) (Gb p.1 0) (arrowPath p.2.2 0))
    (R : Config × CocycleSpace → Plane →L[ℝ] ℝ) (hRm : ∀ v, Measurable fun p => R p v)
    (hRinv : ∀ z, ∀ᵐ p ∂Q, R (jointShift z p) = R p)
    (hRasym : ∀ᵐ p ∂Q, Tendsto (fun z : ℤ × ℤ => |p.2.1 0 z - R p (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (hRind : ∀ (B' : Set Config) (T : Set (ℝ × ℝ)), MeasurableSet B' → MeasurableSet T →
      Q (Prod.fst ⁻¹' B' ∩ {p | slopeCoords (R p) ∈ T}) = P B' * Q {p | slopeCoords (R p) ∈ T}) :
    ∀ᵐ p ∂Q, (R p = a ∧ arrowPath p.2.2 0 = Ga p.1 0) ∨ (R p = b ∧ arrowPath p.2.2 0 = Gb p.1 0) := by
  exact ae_slope_eq_endpoints_proof P hP hab hGa hGb Q hst hcal hbrk R hRm hRinv hRasym hRind

/-! ### Step 7: the mean identity and `λ̄` (lines 1176–1178) -/

/-- **Convergence of the mean slope** (uniform integrability): along a weakly
convergent subsequence, `E_{Q_m^#}[b̃(0, e)] → E_{Q^#}[b̃(0, e)]` for `e ∈ {e₁, e₂}` (`|b^{(u)}(0, e)| ≤ ω_{u,u+e}`,
bounded in `L^{2+ε}(Q_m^#)` by the moment condition in A2 and Jensen, hence uniformly integrable). -/
theorem tendsto_integral_edge_mixture (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b) (_hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (_hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (_hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (_hEs : MeasurableSet Es) (Lam : Config → ℝ) (_hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (_hl : l₁ ≤ l₂)
    (_hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m)) (_hSE : ∀ m, ∀ p ∈ S m, p.1 ∈ Es)
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (_hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) :
    ∀ e ∈ ({(1, 0), (0, 1)} : Set (ℤ × ℤ)), Tendsto (fun m =>
      ∫ x, x.2.1 0 e ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))))) atTop (𝓝 (∫ x, x.2.1 0 e ∂Q)) := by
  exact tendsto_integral_edge_mixture_proof P hP H hHm L B hBm hBH S hS hqs hq φ Q hmix

/-- **Telescoping**: `λ_m := q_m⁻¹ E[1_{S_m} Λ] ∈ [λ₁, λ₂]` and
`E_{Q_m^#}[b(0, e_i)] = a(e_i) + λ_m Δ_J(e_i) + o(1)` for `e_i ∈ {e₁, e₂}`: telescoping along the rows and
columns of `U + K_{L_m}` gives the average `a(e_i) + Λ Δ_J(e_i) + ρ_{m,i}`, `|ρ_{m,i}| ≤ ε_m(ω)` (all `z`
involved lie in `K_{3 L_m}`), and `ρ` is negligible in expectation by Vitali (`min(ε_m, Y_{m,i})`, the moment condition in A2,
stationarity, Minkowski). -/
theorem tendsto_integral_edge_mixture_sub (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b) (_hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (_hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (_hl : l₁ ≤ l₂)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m)) (hSE : ∀ m, ∀ p ∈ S m, p.1 ∈ Es)
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) :
    (∀ m, lamMean P Lam (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m))
        (integrableOn_comp_fst_of_mem_Icc P hLam (hS m) (L m) fun p hp => (hEΛ p.1 (hSE m p hp)).1) ∈
        Icc l₁ l₂) ∧
      ∀ e ∈ ({(1, 0), (0, 1)} : Set (ℤ × ℤ)), Tendsto (fun m =>
        (∫ x, x.2.1 0 e ∂(empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m)))) -
          (a (toPlane e) + lamMean P Lam (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m))
            (integrableOn_comp_fst_of_mem_Icc P hLam (hS m) (L m) fun p hp => (hEΛ p.1 (hSE m p hp)).1) *
              (b - a) (toPlane e))) atTop (𝓝 0) := by
  exact tendsto_integral_edge_mixture_sub_proof P hP H hHm L hL B hBm hBH Es hEs Lam hLam l₁ l₂ hEΛ S hS hSE hqs hq

/-- **The mean slope of the limit**: `λ̄ := Q^#(R = b) ∈ [λ₁, λ₂]`
(convergence of the mean slope and telescoping give `E_{Q^#}[R(z)] = a(z) + λ̄ Δ_J(z)` with `λ̄ = lim λ_m` along the subsequence, since
`Δ_J(e_i) ≠ 0` for some `i`; and `R ∈ {a, b}` gives `E R(z) = a(z) + Q^#(R = b) Δ_J(z)`). -/
theorem measure_slope_eq_mem_Icc (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b) (_hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (_hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (_hl : l₁ ≤ l₂)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m)) (hSE : ∀ m, ∀ p ∈ S m, p.1 ∈ Es)
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) (hst : IsStationaryLaw P Q) (_hcal : IsCalibratedGraphLaw Q)
    (R : Config × CocycleSpace → Plane →L[ℝ] ℝ) (hRm : ∀ v, Measurable fun p => R p v)
    (_hRind : ∀ (B' : Set Config) (T : Set (ℝ × ℝ)), MeasurableSet B' → MeasurableSet T →
      Q (Prod.fst ⁻¹' B' ∩ {p | slopeCoords (R p) ∈ T}) =
        P B' * Q {p | slopeCoords (R p) ∈ T})
    (hRab : ∀ᵐ p ∂Q, (R p = a ∧ arrowPath p.2.2 0 = Ga p.1 0) ∨ (R p = b ∧ arrowPath p.2.2 0 = Gb p.1 0)) (hRmean : ∀ z : ℤ × ℤ, ∫ p, R p (toPlane z) ∂Q = ∫ p, p.2.1 0 z ∂Q) :
    (Q {p | R p = b}).toReal ∈ Icc l₁ l₂ := by
  exact measure_slope_eq_mem_Icc_proof P hP hab H hHm L hL B hBm hBH Es hEs Lam hLam l₁ l₂ hEΛ S hS hSE hqs hq φ hφ Q hmix hst R hRm hRab hRmean

/-! ### Step 8: the cell-average identity (line 1180) -/

/-- **The flow identity**: under A2, almost surely, for every `N`
and offset `U ∈ K_N`, `M_0^N[Γ⋆, end h(ω)] = |K_N|⁻¹ ∑_{u ∈ U + K_N} M_0^{θ_u ω}[Γ⋆, end 𝒢^{(u)}(0)]` with
`𝒢^{(u)}(0) = h(u; ω) - u` (all-root coalescence: `end h(u) = end h(0)`, and the cut mass depends only on the
end; covariance of the cut masses with `z = u`; `cellMass` at `v = 0`, `U ∈ K_N` has block origin `U`). -/
theorem ae_cellMass_eq_avg_shift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (_hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) :
    ∀ᵐ ω ∂P, ∀ (N : ℕ) (U : ℤ × ℤ), U ∈ boxFinset N →
      cellMass M (Gm ω 0) N ω U 0 (H ω 0) = ((boxFinset N).card : ℝ)⁻¹ *
        ∑ k ∈ boxFinset N, cutMass (M (latticeShift (U + k) ω) 0) (latticeShift (U + k) ω) 0
          (Gm (latticeShift (U + k) ω) 0) (fun j => H ω (U + k) j - (U + k)) := by
  exact ae_cellMass_eq_avg_shift_proof P hP hGm M hM H hH

/-- **The flow identity in the mixture**: for Borel `S ⊆ Ω × K_N` of positive
measure, `q⁻¹ E[1_S M_0^N[Γ⋆, end h]] = ∫ M_0^{ω̃}[Γ⋆, end 𝒢̃(0)] dQ_N^#` (the flow identity and `arrowPath (d^{(u)}) 0 =
h(u) - u` by compatible arrows; the integrand is measurable on the metric event by joint measurability of the cut masses). -/
theorem integral_cellMass_eq_integral_empMixture (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (N : ℕ)
    {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S) (hSN : S ⊆ univ ×ˢ ↑(boxFinset N))
    (hq : 0 < (P.prod (uniformBox N)) S) :
    ((P.prod (uniformBox N)) S).toReal⁻¹ *
        ∫ p in S, cellMass M (Gm p.1 0) N p.1 p.2 0 (H p.1 0) ∂(P.prod (uniformBox N)) =
      ∫ x, cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0) ∂(empMixture P H hHm B hBm S hS N hq) := by
  exact integral_cellMass_eq_integral_empMixture_proof P hP hGm M hM H hHm hH B hBm hBH N hS hSN hq

/-! ### Step 9: the limit of the test functions (lines 1182–1186) -/

/-- **Convergence of the test functions**: for each `k`, `∫ Φ_k dQ_m^# →
∫ Φ_k dQ^#` along the subsequence (the Tietze convergence statement for weak limits with a common marginal, applied with `Ξ = ξ_k` Borel, the continuous bounded `Φ_k` on
`(prefixes × prefixes × [0, 1]²) × 𝒞`, and the convergence of the `Ω`-marginals). -/
theorem tendsto_integral_phiK (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (_hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (_hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (_hEs : MeasurableSet Es) (Lam : Config → ℝ) (_hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (_hl : l₁ ≤ l₂)
    (_hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m)) (_hSE : ∀ m, ∀ p ∈ S m, p.1 ∈ Es)
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) (k : ℕ) :
    Tendsto (fun m => ∫ x, phiK M Gm Ga Gb k x ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))))) atTop
      (𝓝 (∫ x, phiK M Gm Ga Gb k x ∂Q)) := by
  exact tendsto_integral_phiK_proof P hP hGa hGb hGm M hM H hHm L hL B hBm S hS hqs hq φ hφ Q hmix k

/-- **The limit of the test functions**: `lim_k ∫ Φ_k dQ^# = c_a + λ̄ (c_b - c_a)`
with `λ̄ = Q^#(R = b)` (on `{R = a}` the arrow path is `G_a(0)` so `Φ_k = u_a`; on `{R = b}` it is `G_b(0)`,
and `G_a(0)[0, k] ≠ G_b(0)[0, k]` for large `k` as the rays differ, so `Φ_k = u_b`; independence of `R` and `ω̃`,
and `ω̃ ∼ P`). -/
theorem tendsto_integral_phiK_limit (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (Q : Measure (Config × CocycleSpace))
    [IsProbabilityMeasure Q] (hQm : Q.map Prod.fst = P) (R : Config × CocycleSpace → Plane →L[ℝ] ℝ) (hRm : ∀ v, Measurable fun p => R p v)
    (hRind : ∀ (B' : Set Config) (T : Set (ℝ × ℝ)), MeasurableSet B' → MeasurableSet T →
      Q (Prod.fst ⁻¹' B' ∩ {p | slopeCoords (R p) ∈ T}) =
        P B' * Q {p | slopeCoords (R p) ∈ T})
    (hRab : ∀ᵐ p ∂Q, (R p = a ∧ arrowPath p.2.2 0 = Ga p.1 0) ∨ (R p = b ∧ arrowPath p.2.2 0 = Gb p.1 0)) :
    Tendsto (fun k => ∫ x, phiK M Gm Ga Gb k x ∂Q) atTop
      (𝓝 ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + (Q {p | R p = b}).toReal * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))) := by
  exact tendsto_integral_phiK_limit_proof P hP hab hGa hGb hGm hne M hM Q hQm R hRm hRind hRab

/-! ### Step 10: the squeeze (lines 1186–1190) -/

/-- **The exceptional sets of the squeeze**: the exceptional sets satisfy
`limsup_m Q_m^#(bad_k) ≤ Q^#(bad_k)` (closed sets for weak limits; `bad_k` is clopen: it depends on finitely many
coordinates) and `Q^#(bad_k) → 0` as `k → ∞` (`𝒢̃(0)` is `G_a(0)` or `G_b(0)` `Q^#`-a.s. by the disintegration over the
slope, the three rays have pairwise distinct ends, so `k`-prefixes are pairwise distinct for large `k`). The order
`−a, a, b` of the ends of `G_{-a}(0), G_a(0), G_b(0)` (`IsGap` and the comparison of the order of ends with the
order of slopes) is used. -/
theorem limsup_empMixture_badK_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (_hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (_hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (_hEs : MeasurableSet Es) (Lam : Config → ℝ) (_hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (_hl : l₁ ≤ l₂)
    (_hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m)) (_hSE : ∀ m, ∀ p ∈ S m, p.1 ∈ Es)
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q)
    (hgraph : ∀ᵐ p ∂Q, arrowPath p.2.2 0 = Ga p.1 0 ∨ arrowPath p.2.2 0 = Gb p.1 0) :
    (∀ k, limsup (fun m => (empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m)))) (badK Ga Gb Gm k)) atTop ≤
        Q (badK Ga Gb Gm k)) ∧
      Tendsto (fun k => Q (badK Ga Gb Gm k)) atTop (𝓝 0) := by
  exact limsup_empMixture_badK_le_proof P hP hab hGa hGb hGm H hHm L hL B hBm S hS hqs hq φ hφ Q hmix hgraph

/-- **The squeeze error**: `∫ (η_{a,k} + η_{b,k}) dQ_m^# → E_P[η_{a,k} +
η_{b,k}]` as `m → ∞` (a bounded Borel function of `ω̃` and the setwise marginal convergence), and
`E_P[η_{a,k} + η_{b,k}] → 0` as `k → ∞` (decrease of the masses `η_{s,k}` to `0` and dominated convergence). -/
theorem tendsto_integral_etaStep (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (_hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (_hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (_hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (_hEs : MeasurableSet Es) (Lam : Config → ℝ) (_hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (_hl : l₁ ≤ l₂)
    (_hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m)) (_hSE : ∀ m, ∀ p ∈ S m, p.1 ∈ Es)
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (_hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) :
    (∀ k, Tendsto (fun m => ∫ x, (etaStep M Ga x.1 k + etaStep M Gb x.1 k)
        ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))))) atTop
      (𝓝 (∫ ω, (etaStep M Ga ω k + etaStep M Gb ω k) ∂P))) ∧
      Tendsto (fun k => ∫ ω, (etaStep M Ga ω k + etaStep M Gb ω k) ∂P) atTop (𝓝 0) := by
  exact tendsto_integral_etaStep_proof P hP hGa hGb M hM H hHm L hL B hBm S hS hqs hq φ hφ

/-- **The limit of the mean cut mass**: along the subsequence,
`∫ M_0^{ω̃}[Γ⋆, end 𝒢̃(0)] dQ_m^# → c_a + λ̄ (c_b - c_a)` with `λ̄ = Q^#(R = b)` (off `bad_k` the integrand differs
from `Φ_k` by at most `η_{a,k} + η_{b,k}` by the squeeze; on `bad_k` both lie in `[0, 1]`; the limit of the test
functions, the exceptional sets and the squeeze error, and the open-set statement for weak limits for the complements). -/
theorem tendsto_integral_cutMass_endpoint (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (_hEs : MeasurableSet Es) (Lam : Config → ℝ) (_hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (_hl : l₁ ≤ l₂)
    (_hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m)) (_hSE : ∀ m, ∀ p ∈ S m, p.1 ∈ Es)
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q)
    (hst : IsStationaryLaw P Q) (_hcal : IsCalibratedGraphLaw Q) (R : Config × CocycleSpace → Plane →L[ℝ] ℝ) (hRm : ∀ v, Measurable fun p => R p v)
    (hRind : ∀ (B' : Set Config) (T : Set (ℝ × ℝ)), MeasurableSet B' → MeasurableSet T →
      Q (Prod.fst ⁻¹' B' ∩ {p | slopeCoords (R p) ∈ T}) =
        P B' * Q {p | slopeCoords (R p) ∈ T})
    (hRab : ∀ᵐ p ∂Q, (R p = a ∧ arrowPath p.2.2 0 = Ga p.1 0) ∨ (R p = b ∧ arrowPath p.2.2 0 = Gb p.1 0)) :
    Tendsto (fun m => ∫ x, cutMass (M x.1 0) x.1 0 (Gm x.1 0) (arrowPath x.2.2 0)
        ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))))) atTop
      (𝓝 ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + (Q {p | R p = b}).toReal * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))) := by
  exact tendsto_integral_cutMass_endpoint_proof P hP hab hGa hGb hGm hne M hM H hHm hH L hL B hBm hBH S hS hqs hq φ hφ Q hmix hst R hRm hRind hRab

/-! ### Step 11: the concentration claim (lines 1158–1160, 1190) -/

/-- **Concentration, upper side**: under the standing
data and the affine estimate on `E_*` (`Λ ∈ [λ₁, λ₂]`), for every `δ > 0`,
`(P ⊗ Unif(K_{L_m}))(ω ∈ E_*, M_0^{L_m}[Γ⋆, end h] > c_a + λ₂ (c_b - c_a) + 2δ) → 0`. Otherwise
`q_m ≥ q_* > 0` along a subsequence; a further subsequence with a weak limit, its stationarity, the calibrated
cocycle, the order of the limit graph, the slope of the limit cocycle, the disintegration over the slope, the mean
slope and the flow identity in the mixture, and the limit of the mean cut mass give
`lim_m q_m⁻¹ E[1_{E_{**,m}} M_0^{L_m}] = c_a + λ̄ (c_b - c_a) ≤ c_a + λ₂ (c_b - c_a)`, contradicting the
pointwise lower bound `> c_a + λ₂ (c_b - c_a) + 2δ` on `E_{**,m}`. -/
theorem tendsto_measure_cellMass_gt (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (_hl : l₁ ≤ l₂)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m => (P.prod (uniformBox (L m)))
      {p | p.1 ∈ Es ∧ (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) + 2 * δ <
        cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0)}) atTop (𝓝 0) := by
  exact tendsto_measure_cellMass_gt_proof P hP hab hGa hGb hGm hne M hM H hHm hH L hL B hBm hBH Es hEs Lam hLam l₁ l₂ hEΛ hδ

/-- **Concentration, lower side**: the symmetric lower event, treated
identically: the same for `M_0^{L_m}[Γ⋆, end h] < c_a + λ₁ (c_b - c_a) - 2δ` (the limit `c_a + λ̄ (c_b - c_a) ≥
c_a + λ₁ (c_b - c_a)` contradicts the pointwise upper bound). -/
theorem tendsto_measure_cellMass_lt (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (_hl : l₁ ≤ l₂)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m => (P.prod (uniformBox (L m)))
      {p | p.1 ∈ Es ∧ cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0) <
        (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) - 2 * δ}) atTop (𝓝 0) := by
  exact tendsto_measure_cellMass_lt_proof P hP hab hGa hGb hGm hne M hM H hHm hH L hL B hBm hBH Es hEs Lam hLam l₁ l₂ hEΛ hδ

/-- **The concentration claim**: `(P ⊗ Unif(K_{L_m}))(ω ∈ E_*, M_0^{L_m}[Γ⋆, end h] ∉ J_δ)
→ 0` with `J_δ = [c_a + λ₁ (c_b - c_a) - 2δ, c_a + λ₂ (c_b - c_a) + 2δ]` (upper and lower sides, union bound). -/
theorem tendsto_measure_cellMass_notMem (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (_hl : l₁ ≤ l₂)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m => (P.prod (uniformBox (L m)))
      {p | p.1 ∈ Es ∧ cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0) ∉
        Icc ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) - 2 * δ) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) + 2 * δ)}) atTop (𝓝 0) := by
  exact tendsto_measure_cellMass_notMem_proof P hP hab hGa hGb hGm hne M hM H hHm hH L hL B hBm hBH Es hEs Lam hLam l₁ l₂ hEΛ hδ

/-! ### Steps 12–13: the bracketing rays and the final sandwich (lines 1192–1196) -/

/-- **Bracketing rays**: there are Borel rays `g_-(ω), g_+(ω)` and a
Borel depth `K_h(ω)` such that almost surely `G_a(0) ≺ g_- ≺ h(0) ≺ g_+ ≺ G_b(0)` in `𝒪_J(0)` and `g_±` are
`K_h`-good (ccw-isolated; Borel cylinder maxima; rays of `𝒪_J(0)` approaching `G_a(0)` and `G_b(0)` from
inside, by inward prefix approximation, which are cofinal). This needs `h(0)` to be neither
the first nor the last end of `𝒪_J(0)` (the approaching sequences and their cofinality). -/
theorem exists_borel_bracketing_rays (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) :
    ∃ (gm gp : Config → ℕ → ℤ × ℤ) (Kh : Config → ℕ), (∀ k, Measurable fun ω => gm ω k) ∧
      (∀ k, Measurable fun ω => gp ω k) ∧ Measurable Kh ∧
      ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (gm ω) (H ω 0) ∧ EndsCCW (H ω 0) (gp ω) (Gb ω 0) ∧
        IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gm ω) ∧ IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gp ω) := by
  exact exists_borel_bracketing_rays_proof P hP hab hGa hGb hGm H hHm hH

/-- **The sandwich inequality**: in the setting of the flow-label statement (`ν_{L_m} ⇒ ν`,
`Ψ` with property (a)), with the bracketing data and `δ > 0`, `k ≥ 0`:
`P(E_* ∩ {K_h ≤ k}) ≤ ν(ω ∈ E_*, K_h ≤ k, Ψ ∈ J_δ)`. On `K_h ≤ k`, exact stabilization at `0` and the
cut-order monotonicity of cell masses give `φ_{L_m}(0, e⃗_k(g_-)) ≤ M_0^{L_m}[Γ⋆, end h] ≤ φ_{L_m}(0, e⃗_k(g_+))`; apply the
closed-set statement for weak limits to `ξ_br = (1_{E_*}, 1_{K_h ≤ k}, e⃗_k(g_-), e⃗_k(g_+))` and the closed set `F_sand`,
using the concentration claim for the limsup of the left side; under `ν` both `φ(0, e⃗_k(g_±))` equal `Ψ` a.s.
(property (a)). -/
theorem measure_le_flowLimit_sandwich (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (_hl : l₁ ≤ l₂)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (Ψ : Config × FlowSpace → ℝ) (_hΨm : Measurable Ψ)
    (hΨa : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ),
        IsGoodRay (Gm p.1 u) p.1 u k g → EndsCCW (Ga p.1 u) g (Gb p.1 u) → ∀ n, k ≤ n →
          ∀ e : DirEdge, e.1 = (g (n - 1), g n) → (p.2 u e : ℝ) = Ψ p)
    (gm gp : Config → ℕ → ℤ × ℤ) (hgm : ∀ k, Measurable fun ω => gm ω k)
    (hgp : ∀ k, Measurable fun ω => gp ω k) (Kh : Config → ℕ) (hKh : Measurable Kh)
    (hbr : ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (gm ω) (H ω 0) ∧ EndsCCW (H ω 0) (gp ω) (Gb ω 0) ∧
      IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gm ω) ∧ IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gp ω)) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    P (Es ∩ {ω | Kh ω ≤ k}) ≤ (ν : Measure (Config × FlowSpace))
      {p | p.1 ∈ Es ∧ Kh p.1 ≤ k ∧ Ψ p ∈
        Icc ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) - 2 * δ) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) + 2 * δ)} := by
  exact measure_le_flowLimit_sandwich_proof P hP hab hGa hGb hGm hne M hM hΩs H hHm hH L hL B hBm hBH Es hEs Lam hLam l₁ l₂ hEΛ νs hνs ν hν Ψ hΨa gm gp hgm hgp Kh hKh hbr hδ k

/-- **The support of `μ_Ψ`**: if moreover `P(E_*) > 0` and
`Ψ` is independent of `ω` (property (b): the law of `(ω, Ψ)` is `P ⊗ μ_Ψ`), then
`μ_Ψ([c_a + λ₁ (c_b - c_a), c_a + λ₂ (c_b - c_a)]) = 1` (the sandwich inequality gives `P(E_* ∩ {K_h ≤ k}) μ_Ψ(J_δ) ≥
P(E_* ∩ {K_h ≤ k})`; let `k → ∞` then `δ ↓ 0`; `μ_Ψ` is a probability measure). -/
theorem measure_flowLabel_interval_eq_one (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
    (l₁ l₂ : ℝ) (_hl : l₁ ≤ l₂)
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
      IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gm ω) ∧ IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gp ω)) (hpos : 0 < P Es) :
    ((ν : Measure (Config × FlowSpace)).map Ψ)
      (Icc ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P))) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))) = 1 := by
  exact measure_flowLabel_interval_eq_one_proof P hP hab hGa hGb hGm hne M hM hΩs H hHm hH L hL B hBm hBH Es hEs Lam hLam l₁ l₂ hEΛ νs hνs ν hν Ψ hΨm hΨa hΨb gm gp hgm hgp Kh hKh hbr hpos

end AhlbergHoffman.A2.PartD
