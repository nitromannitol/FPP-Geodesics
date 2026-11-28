/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.AssemblyCutCylinder
public import AhlbergHoffman.A2.PartD.Route.AssemblyE2
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms2
public import AhlbergHoffman.A2.PartD.Route.GapMass
public import AhlbergHoffman.A2.PartD.Route.Psi.Collapse.Main
public import AhlbergHoffman.A2.PartD.Route.Psi.Collapse.PastForks
public import AhlbergHoffman.A2.PartD.Route.Psi.Step1.Main
public import AhlbergHoffman.A2.PartD.Route.Psi.Step1.Order
public import AhlbergHoffman.A2.PartD.Route.Psi.Step2Kernel.Good
public import AhlbergHoffman.A2.PartD.Route.Psi.Step2Kernel.Kernel
public import AhlbergHoffman.A2.PartD.Route.Psi.Step4.Counting
public import AhlbergHoffman.A2.PartD.Route.Psi.Step4.NoAtoms
public import AhlbergHoffman.A2.PartD.Route.Psi.Support.SupportMean

/-!
# The steps of the flow-label proposition

Together these statements prove the main statement `exists_flowLabel` (`Obligations/Psi.lean`); its assembly from
them is not a separate statement. Objects produced by an earlier step enter later steps as explicit parameters with
exactly the properties that step proves.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-! ### Step 1: stationarity, stabilization and cross-root monotonicity -/

/-- **Weak limits of the flow laws**: under A2, for an equal-splitting family
`M` and a canonical cut family `Gm`, any weak limit `ν` of the flow laws `ν_{L_m}` has `Ω`-marginal `P` and is
invariant under the joint shifts `θ̃_z`. Argument: every `ν_N` has these two properties, and
`Prod.fst` and `(ω, φ) ↦ (θ_z ω, θ_z φ)` are continuous, so the properties pass to weak limits. -/
theorem flowLimit_stationary_marginal (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν)) :
    (ν : Measure (Config × FlowSpace)).map Prod.fst = P ∧
      ∀ z : ℤ × ℤ, (ν : Measure (Config × FlowSpace)).map
        (fun p => (latticeShift z p.1, flowShift z p.2)) = (ν : Measure (Config × FlowSpace)) := by
  exact flowLimit_stationary_marginal_proof P hP hGm M hM hΩs L νs hνs ν hν

/-- **Stabilization (`F_stab`)**: with the Borel cylinder maxima `gmax`
(`g_{v,Q}`), `ν`-almost surely, simultaneously for all roots `v`, finite paths `Q` of length `k ≥ 1`
with `Cyl_v(Q) ≠ ∅` and `Q` not the prefix of the cut ray, and all `n ≥ k`,
`φ(v, e⃗_n(g_{v,Q})) = φ(v, e⃗_k(g_{v,Q}))`. Argument: by exact stabilization this holds `ν_{L_m}`-almost surely for every
`m`, the event is `(ξ(ω), φ) ∈ F_stab` for a Borel `ξ` valued in the countable discrete `Z` and a closed
`F_stab` (Borel metric event and Borel ray-extendibility), and the closed-set statement for weak limits (with the common
marginal `P`) transfers it to `ν`; intersect over the countably many `(v, Q, n)`. -/
theorem ae_flowLimit_stabilization (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (hgm : ∀ v Q k, Measurable fun ω => gmax v Q ω k)
    (hgmax : ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν)) :
    ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (n : ℕ),
      1 ≤ Q.length → Q.length ≤ n → (cyl p.1 v Q).Nonempty → Q ≠ pathPrefix (Gm p.1 v) Q.length →
        ∀ e e' : DirEdge, e.1 = (gmax v Q p.1 (n - 1), gmax v Q p.1 n) →
          e'.1 = (gmax v Q p.1 (Q.length - 1), gmax v Q p.1 Q.length) → (p.2 v e : ℝ) = p.2 v e' := by
  exact ae_flowLimit_stabilization_proof P hP hGm gmax hgm hgmax M hM hΩs L νs hνs ν hν

/-- **Cross-root monotonicity (`F_ord`)**: with `gmax` as above,
`ν`-almost surely, simultaneously for all coded pairs `(u, Q), (v, Q')` of lengths `k, k' ≥ 1` with nonempty
cylinders and paths not prefixes of the cut rays, `end(g_{u,Q}) ⪯ end(g_{v,Q'})` (cut order at `end(Gm(0))`)
implies `φ(u, e⃗_k(g_{u,Q})) ≤ φ(v, e⃗_{k'}(g_{v,Q'}))`. Argument: if `V_{L_m}(u; U) = V_{L_m}(v; U)` (probability
at least `1 - ‖u - v‖₁ / (2 L_m + 1) → 1`, by the properties of the random-offset blocks, since `L_m → ∞`) then exact
stabilization gives `φ_{L_m}(u, ·) = M_u^{L_m}[Γ⋆, end(g_{u,Q})]
= M_v^{L_m}[Γ⋆, end(g_{u,Q})] ≤ M_v^{L_m}[Γ⋆, end(g_{v,Q'})] = φ_{L_m}(v, ·)`; the event is Borel (Borel end order) and
the closed-set statement applies to the closed `F_ord`. -/
theorem ae_flowLimit_order (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (hgm : ∀ v Q k, Measurable fun ω => gmax v Q ω k)
    (hgmax : ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν)) :
    ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u v : ℤ × ℤ) (Q Q' : List (ℤ × ℤ)),
      1 ≤ Q.length → 1 ≤ Q'.length → (cyl p.1 u Q).Nonempty → (cyl p.1 v Q').Nonempty →
        Q ≠ pathPrefix (Gm p.1 u) Q.length → Q' ≠ pathPrefix (Gm p.1 v) Q'.length →
        EndsLE (Gm p.1 0) (gmax u Q p.1) (gmax v Q' p.1) →
          ∀ e e' : DirEdge, e.1 = (gmax u Q p.1 (Q.length - 1), gmax u Q p.1 Q.length) →
            e'.1 = (gmax v Q' p.1 (Q'.length - 1), gmax v Q' p.1 Q'.length) → (p.2 u e : ℝ) ≤ p.2 v e' := by
  exact ae_flowLimit_order_proof P hP hGm gmax hgm hgmax M hM hΩs L hL νs hνs ν hν

/-- **The event `Σ_good`**: `ν`-almost surely `StabGood` holds, i.e. for all
roots and all `k`-good rays (not only the coded `g_{v,Q}`) the flow is constant on the edges `e⃗_n(g)`, `n ≥ k`
(so `ψ_φ(u, g)` exists and equals `φ(u, e⃗_k(g))`, `isPsiLimit_of_stabGood`), and `end(g) ⪯ end(g')` implies
`φ(u, e⃗_k(g)) ≤ φ(v, e⃗_{k'}(g'))`. Argument: a `k`-good ray equals the coded maximum `g_{u, g[0,k]}` (two rays
from one root with the same end coincide on the metric event; the cut order depends on the cut ray `Gm ω u` only
through its end, which is that of `Gm ω 0`), then stabilization and cross-root monotonicity. -/
theorem ae_flowLimit_stabGood (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (hgm : ∀ v Q k, Measurable fun ω => gmax v Q ω k)
    (hgmax : ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν)) :
    ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), StabGood Gm p := by
  exact ae_flowLimit_stabGood_proof P hP hGm gmax hgm hgmax M hM hΩs L hL νs hνs ν hν

/-! ### Step 2: the conditional distribution, the function `F_ω`, and the collapse -/

/-- **Regular conditional distribution**: under A2, for a
canonical cut family `Gm` and an equal-splitting family `M`, a weak limit `ν` of the flow laws has a Markov
kernel `κ` from `Ω` to `Y` with `ν = P ⊗ κ` which is covariant, `κ(θ_z ω) = θ_z # κ(ω)` for all `z`
(`P`-almost surely, simultaneously), and under which `StabGood` holds `κ(ω)`-almost surely for `P`-a.e. `ω`.
Argument: `condKernel` of the disintegration over the standard Borel `Y` with `ν`'s `Ω`-marginal `P`;
covariance by uniqueness of the disintegration since `θ̃_z # ν = ν` and `θ_z # P = P` (`Y` is countably
generated), for each of the countably many `z`; the good event by the event `Σ_good` and `ae_ae_of_ae_compProd`. -/
theorem exists_flowKernel (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν)) :
    ∃ κ : Kernel Config FlowSpace, IsMarkovKernel κ ∧
      (ν : Measure (Config × FlowSpace)) = P.compProd κ ∧
      (∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, κ (latticeShift z ω) = (κ ω).map (flowShift z)) ∧
      (∀ᵐ ω ∂P, ∀ᵐ φ ∂(κ ω), StabGood Gm (ω, φ)) := by
  exact exists_flowKernel_proof P hP hGm M hM hΩs L hL νs hνs ν hν

/-- **Cut order versus the order of `𝒪_J`**:
under A2, for a component `J = (a, b)`, canonical `G_a, G_b` and the canonical cut family `G_{-a}`, almost
surely, no ray of `𝒪_J` (at any root) has the end of `G_{-a}`, and for rays `g, g'` of `𝒪_J` (at any
roots) the cut order at `end(G_{-a}(0))` is the order of `𝒪_J` read from `G_a`:
`end(g) ⪯ end(g') ↔ end(g) = end(g') ∨ (G_a, g, g')` in strict counterclockwise order. Argument: the slopes
`-a, a, b` are in counterclockwise order with `b` in the open half-circle after `a` (`J` lies in a corner arc,
and `D` is `D₄`-symmetric), so by the correspondence between the order of slopes and the order of ends the ends
`G_{-a}, G_a, g, g', G_b` are in cyclic counterclockwise order. -/
theorem ae_endsLE_iff_endsCCW_of_mem_gap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a)) :
    ∀ᵐ ω ∂P, ∀ (x x' : ℤ × ℤ) (g g' : ℕ → ℤ × ℤ), g ∈ rays ω x → EndsCCW (Ga ω x) g (Gb ω x) →
      g' ∈ rays ω x' → EndsCCW (Ga ω x') g' (Gb ω x') →
        ¬ Coalesce g (Gm ω 0) ∧
          (EndsLE (Gm ω 0) g g' ↔ Coalesce g g' ∨ EndsCCW (Ga ω x) g g') := by
  exact ae_endsLE_iff_endsCCW_of_mem_gap_proof P hP hab hGa hGb hGm

/-- **The function `F_ω`**: under A2 with `𝒪_J` almost surely nonempty at
every root, let `gmax` be the Borel cylinder maxima and `κ` a covariant kernel carrying `StabGood`.
Then `F_ω(h)` (`fOmega`) is defined on all of `𝒪_J` almost surely (its index set is nonempty) and has a
Borel version `F : Ω × (ℕ → ℤ²) → [0, 1]`: almost surely `F` equals `F_ω(h)` for every ray `h ∈ 𝒪_J(x)` at every
root, is covariant (`F_{θ_z ω}(h) = F_ω(h + z)` for rays `h`), tail-invariant (equal on coalescing rays),
nondecreasing in the cut order on rays of `𝒪_J` (at any roots), and equal to `Φ_ω(u, g)` on `k`-good rays
`g ∈ 𝒪_J(u)`. Argument: `F` is the infimum formula with `inf ∅ = 0`, a countable infimum of Borel functions
restricted to Borel events (Borel end order, Borel cylinder maxima, measurability of the kernel; the domain of
`Φ_ω(w, g_{w,Q}(ω))` is a Borel event of `ω`); the index set is nonempty by the strict bracketing of every
`h ∈ 𝒪_J(x)` by two coded ccw-isolated rays of `𝒪_J(x)` (rays of `𝒪_J(x)` approaching its endpoints from inside are
cofinal; `𝒪_J(x)` is infinite by the dichotomy for gaps; cut order versus the order of `𝒪_J`); monotonicity of `Φ_ω`
across roots from `StabGood` integrated against `κ(ω)`; covariance from that of `κ`, of `gmax`
(`g_{v,Q}(θ_z ω) = g_{v+z,Q+z}(ω) - z`) and of `Ga, Gb, Gm`. -/
theorem fOmega_properties (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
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
  exact fOmega_properties_proof P hP hab hGa hGb hGm gmax hgm hgmax κ hκcov hκgood

/-- **The zero–one collapse**: under A2 with `𝒪_J` almost surely nonempty,
let `F : Ω × (ℕ → ℤ²) → [0, 1]` be Borel, covariant and tail-invariant on rays, and nondecreasing in the cut
order on rays of `𝒪_J` (the properties proved of `F_ω` above). Then there is a deterministic `α ∈ [0, 1]` with
`F_ω(h) = α` for every ray `h ∈ 𝒪_J` at every root, almost surely (applied to the Borel version of `F_ω`).
Argument: for rational `q` the class
`{h ∈ 𝒪_J : F_ω(h) ≤ q}` is measurable, covariant, tail-invariant and order-convex (monotonicity and the
comparison of cut order and the order of `𝒪_J`), so by `ae_gap_convex_class` it either contains all of `𝒪_J`
almost surely or has probability `0` of containing a ray from `0` (hence, by covariance, none at any root); set
`α` to the infimum of the `q` of the first kind. -/
theorem exists_const_of_sublevel_classes (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (F : Config → (ℕ → ℤ × ℤ) → ℝ)
    (hF01 : ∀ ω h, F ω h ∈ Icc (0 : ℝ) 1)
    (hFm : Measurable (fun p : Config × (ℕ → ℤ × ℤ) => F p.1 p.2))
    (hFcov : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (h : ℕ → ℤ × ℤ), h ∈ rays (latticeShift z ω) (h 0) →
      F (latticeShift z ω) h = F ω (fun k => h k + z))
    (hFtail : ∀ᵐ ω ∂P, ∀ h h' : ℕ → ℤ × ℤ, h ∈ rays ω (h 0) → h' ∈ rays ω (h' 0) → Coalesce h h' →
      F ω h = F ω h')
    (hFmono : ∀ᵐ ω ∂P, ∀ (x x' : ℤ × ℤ) (h h' : ℕ → ℤ × ℤ), h ∈ rays ω x → EndsCCW (Ga ω x) h (Gb ω x) →
      h' ∈ rays ω x' → EndsCCW (Ga ω x') h' (Gb ω x') → EndsLE (Gm ω 0) h h' → F ω h ≤ F ω h') :
    ∃ α : ℝ, α ∈ Icc (0 : ℝ) 1 ∧ ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (h : ℕ → ℤ × ℤ), h ∈ rays ω x →
      EndsCCW (Ga ω x) h (Gb ω x) → F ω h = α := by
  exact exists_const_of_sublevel_classes_proof P hP hab hGa hGb hGm hne F hF01 hFm hFcov hFtail hFmono

/-- **The common value `Ψ`**: under A2 with `𝒪_J` almost surely nonempty,
let `κ` be a Markov kernel with `ν = P ⊗ κ`, covariant, and carrying `StabGood`, and let `α ∈ [0, 1]`
satisfy `Φ_ω(u, g) = α` for `k`-good rays `g ∈ 𝒪_J(u)` (`k ≥ 1`) almost surely, wherever `Φ_ω(u, g)` is defined
(by `StabGood` under `κ(ω)` it is defined there, `isPsiLimit_of_stabGood`). Then there is a
Borel `Ψ : Ω × Y → [0, 1]`, invariant `ν`-almost surely under every joint shift, which `ν`-almost surely
satisfies the first assertion of clause (a) (`FlowAgrees`) and has `E_ν Ψ = α`. Argument: for two good
rays of `𝒪_J` at any roots, `ψ_φ(u₂, g₂) - ψ_φ(u₁, g₁) ≥ 0` `κ(ω)`-a.s. (`StabGood`, totality of the cut order,
cut order versus the order of `𝒪_J`) with `κ(ω)`-integral `α - α = 0`, so the values agree `κ(ω)`-a.s.; take `Ψ` the
value on the first coded ccw-isolated ray of `𝒪_J(0)` (`0` off the good event), intersecting over countably many pairs. -/
theorem exists_flowLabel_of_collapse (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (ν : ProbabilityMeasure (Config × FlowSpace))
    (κ : Kernel Config FlowSpace) [IsMarkovKernel κ]
    (hκν : (ν : Measure (Config × FlowSpace)) = P.compProd κ)
    (_hκcov : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, κ (latticeShift z ω) = (κ ω).map (flowShift z))
    (hκgood : ∀ᵐ ω ∂P, ∀ᵐ φ ∂(κ ω), StabGood Gm (ω, φ))
    (α : ℝ) (_hα01 : α ∈ Icc (0 : ℝ) 1)
    (hα : ∀ᵐ ω ∂P, ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k → IsGoodRay (Gm ω u) ω u k g →
      EndsCCW (Ga ω u) g (Gb ω u) → ∀ hd : ∀ᵐ φ ∂(κ ω), ∃ y, IsPsiLimit φ u g y, phiMean κ ω u g hd = α) :
    ∃ Ψ : Config × FlowSpace → ℝ, Measurable Ψ ∧ (∀ p, Ψ p ∈ Icc (0 : ℝ) 1) ∧
      (∀ z : ℤ × ℤ, (fun p => Ψ (latticeShift z p.1, flowShift z p.2)) =ᵐ[(ν : Measure (Config × FlowSpace))] Ψ) ∧
      (∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), FlowAgrees Gm Ga Gb Ψ p) ∧
      ∫ p, Ψ p ∂(ν : Measure (Config × FlowSpace)) = α := by
  exact exists_flowLabel_of_collapse_proof P hP hab hGa hGb hGm hne ν κ hκν hκgood α hα

/-- **The second assertion of clause (a)**: under A2 with `𝒪_J` almost surely
nonempty, if `Ψ` satisfies the first assertion of clause (a) `ν`-almost surely, then `ν`-almost surely, for every
root `u`, every ray `g ∈ 𝒪_J(u)` and every `n` with `g[0, n]` different from the `n`-step prefixes of
`G_{-a}(u), G_a(u), G_b(u)`, one has `φ(u, e⃗_n(g)) = Ψ`. Argument: `Cyl_u(g[0, n])` is an interval of the cut
order (order-convexity of cut-avoiding cylinders) containing `g` but neither `G_a(u)` nor `G_b(u)`, hence inside
`𝒪_J(u)`; its maximum `g_{u,g[0,n]}` is `n`-good in `𝒪_J(u)` with the same `n`-th edge as `g`; apply the first
assertion; `ν` has `Ω`-marginal `P`, so the `P`-almost sure facts hold `ν`-almost surely. -/
theorem ae_flowLabel_past_forks (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (Ψ : Config × FlowSpace → ℝ)
    (hΨ : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), FlowAgrees Gm Ga Gb Ψ p) :
    ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays p.1 u →
      EndsCCW (Ga p.1 u) g (Gb p.1 u) → ∀ n : ℕ, pathPrefix g n ≠ pathPrefix (Gm p.1 u) n →
        pathPrefix g n ≠ pathPrefix (Ga p.1 u) n → pathPrefix g n ≠ pathPrefix (Gb p.1 u) n →
          ∀ e : DirEdge, e.1 = (g (n - 1), g n) → (p.2 u e : ℝ) = Ψ p := by
  exact ae_flowLabel_past_forks_proof P hP hab hGa hGb hGm M hM hΩs L νs hνs ν hν Ψ hΨ

/-! ### Step 3: independence -/

/-- **`Ψ` is independent of `ω`**: under A2, let `ν` be a weak limit of the
flow laws (so `ν` is stationary with `Ω`-marginal `P`) and `Ψ : Ω × Y → [0, 1]` Borel and `ν`-almost
surely invariant under every joint shift. Then the law of `(ω, Ψ)` under `ν` is `P ⊗ μ_Ψ`. Argument: for bounded
Borel `H, G`, invariance gives `E_ν[H(Ψ) G(ω)] = E_ν[H(Ψ) G(θ_z ω)]`; average over `z ∈ K_M` and let `M → ∞`:
the square ergodic theorem (`ae_tendsto_latticeSquareAverage_of_assumptionA2`, a.s. convergence of box
averages, hence `L¹` by dominated convergence for bounded `G`) gives `E_ν[H(Ψ) G(ω)] = E_ν[H(Ψ)] E_P[G]`. -/
theorem map_pair_flowLabel_eq_prod (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (Ψ : Config × FlowSpace → ℝ) (hΨm : Measurable Ψ) (_hΨ01 : ∀ p, Ψ p ∈ Icc (0 : ℝ) 1)
    (hΨinv : ∀ z : ℤ × ℤ, (fun p => Ψ (latticeShift z p.1, flowShift z p.2)) =ᵐ[(ν : Measure (Config × FlowSpace))] Ψ) :
    (ν : Measure (Config × FlowSpace)).map (fun p => (p.1, Ψ p)) =
      P.prod ((ν : Measure (Config × FlowSpace)).map Ψ) := by
  exact map_pair_flowLabel_eq_prod_proof P hP hGm M hM hΩs L νs hνs ν hν Ψ hΨm hΨinv

/-! ### Step 4: atomlessness, support and mean -/

/-- **The first two coded ccw-isolated rays**: under A2 with `𝒪_J` almost surely
nonempty, there are Borel `a_0, b_0 : Ω → (ℕ → ℤ²)` and `K_* : Ω → ℕ` such that almost surely `a_0(ω), b_0(ω)`
are rays of `𝒪_J(0)` with `end(a_0) ≺ end(b_0)` in the cut order, and both are `k`-good for every `k ≥ max(1, K_*(ω))`.
Argument: `a_0, b_0` are the first two (in a fixed enumeration of the countable code set `(0, Q)`) coded
rays `g_{0,Q}(ω) ∈ 𝒪_J(0)` with distinct ends (they exist by the strict bracketing of `F_ω` and `𝒪_J(0)`
infinite), `K_* = max(|Q₁|, |Q₂|)`; a `k`-good ray is `m`-good for `m ≥ k`; Borel by Borel ray-extendibility,
the Borel end order and the Borel cylinder maxima. -/
theorem exists_firstTwoCodedRays (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) :
    ∃ (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ),
      (∀ i, Measurable fun ω => a0 ω i) ∧ (∀ i, Measurable fun ω => b0 ω i) ∧ Measurable K0 ∧
      ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (a0 ω) (Gb ω 0) ∧ EndsCCW (Ga ω 0) (b0 ω) (Gb ω 0) ∧
        EndsLT (Gm ω 0) (a0 ω) (b0 ω) ∧
        ∀ k : ℕ, 1 ≤ k → K0 ω ≤ k →
          IsGoodRay (Gm ω 0) ω 0 k (a0 ω) ∧ IsGoodRay (Gm ω 0) ω 0 k (b0 ω) := by
  exact exists_firstTwoCodedRays_proof P hP hab hGa hGb hGm hne

/-- **The counting bound**: under A2, for an equal-splitting family `M`, a
canonical cut family `Gm`, Borel `a_0, b_0, K_*` as above (both `k`-good for `k ≥ max(1, K_*)`, with
`end(a_0) ≺ end(b_0)`), `k ≥ 1`, `α ∈ ℝ`, `ε > 0` and `N`: almost surely, for every offset `U ∈ K_N`,
`|A_N(k; ω, U)| ≤ 2ε · 4^k |K_N|` (pathwise), and
`(P ⊗ Unif(K_N))(0 ∈ A_N(k; ω, U)) ≤ 2ε · 4^k`. Argument: for `v ∈ A_N` the cylinder `Cyl_v(b_v[0,k])` lies in
`(end a_v, end b_v]` (order-convexity) and has mass at least `4^{-k}`; with `η_- = min end(a_v)`, `η_+ = max end(b_v)`,
`2ε > L_V(η_+) - L_V(η_-) ≥ |A_N| 4^{-k} / |V|`; for the second bound, covariance of the blocks and of `M`,
`θ_z # P = P`, and averaging over `w ∈ K_N`. -/
theorem hitSet_card_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ)
    (ha0 : ∀ i, Measurable fun ω => a0 ω i) (hb0 : ∀ i, Measurable fun ω => b0 ω i)
    (hK0 : Measurable K0)
    (hgood : ∀ᵐ ω ∂P, ∀ k : ℕ, 1 ≤ k → K0 ω ≤ k →
      IsGoodRay (Gm ω 0) ω 0 k (a0 ω) ∧ IsGoodRay (Gm ω 0) ω 0 k (b0 ω))
    (hlt : ∀ᵐ ω ∂P, EndsLT (Gm ω 0) (a0 ω) (b0 ω))
    (k : ℕ) (hk : 1 ≤ k) (α ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    (∀ᵐ ω ∂P, ∀ U ∈ boxFinset N,
      ((hitSet M Gm a0 b0 K0 k α ε N ω U).card : ℝ) ≤ 2 * ε * 4 ^ k * (boxFinset N).card) ∧
    (P.prod (uniformBox N)) {p : Config × (ℤ × ℤ) | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N p.1 p.2} ≤
      ENNReal.ofReal (2 * ε * 4 ^ k) := by
  exact hitSet_card_le_proof P hP hGm M hM a0 b0 K0 ha0 hb0 hK0 hgood hlt k hk α ε hε N

/-- **Atomlessness**: under A2 with `𝒪_J` almost surely nonempty, let `ν`
be a weak limit of the flow laws, `a_0, b_0, K_*` as above (with `a_0, b_0 ∈ 𝒪_J(0)`) and `Ψ` Borel
satisfying the first assertion of (a) `ν`-almost surely. Then `μ_Ψ = ν(Ψ ∈ ·)` has no atoms. Argument: given
`α, δ, ε`, choose `k` with `P(K_* > k) < δ`; `ν(Ψ ∈ (α - ε, α + ε)) ≤ δ + ν((ξ''(ω), φ) ∈ O_hit)` with the open
`O_hit` (the first assertion of (a) for `a_0, b_0`), the open-set statement for weak limits and exact stabilization give
`≤ δ + liminf_m ν_{L_m}(…) ≤ δ + 2ε·4^k` by the counting bound (second bound); let `ε ↓ 0`, then `δ ↓ 0`. -/
theorem noAtoms_flowLabel (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (_hGa : IsCanonicalFamily P Ga a) (_hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (_hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ)
    (ha0 : ∀ i, Measurable fun ω => a0 ω i) (hb0 : ∀ i, Measurable fun ω => b0 ω i)
    (hK0 : Measurable K0)
    (habK : ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (a0 ω) (Gb ω 0) ∧ EndsCCW (Ga ω 0) (b0 ω) (Gb ω 0) ∧
      EndsLT (Gm ω 0) (a0 ω) (b0 ω) ∧ ∀ k : ℕ, 1 ≤ k → K0 ω ≤ k →
        IsGoodRay (Gm ω 0) ω 0 k (a0 ω) ∧ IsGoodRay (Gm ω 0) ω 0 k (b0 ω))
    (Ψ : Config × FlowSpace → ℝ) (hΨm : Measurable Ψ)
    (hΨ : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), FlowAgrees Gm Ga Gb Ψ p) :
    NullSingletonClass ((ν : Measure (Config × FlowSpace)).map Ψ) := by
  exact noAtoms_flowLabel_proof P hP hGm M hM hΩs L νs hνs ν hν a0 b0 K0 ha0 hb0 hK0 habK Ψ hΨm hΨ

/-- **Support and mean**: under the hypotheses of atomlessness and `Ψ ∈ [0, 1]`,
`μ_Ψ` is carried by `[c_a, c_b]` and `E_ν Ψ ∈ (c_a, c_b)`, where `c_a = E[M_0[Γ⋆, G_a(0)]]` and
`c_b = E[M_0[Γ⋆, G_b(0))]`. Argument: for a `k`-good `g ∈ 𝒪_J(0)`, `M_0^{L_m}[Γ⋆, G_a(0)] ≤ φ_{L_m}(0, e⃗_k(g)) ≤
M_0^{L_m}[Γ⋆, G_b(0))` (exact stabilization and the two-sided bracket); the outer terms are block averages of the
covariant stationary variables `M_0[Γ⋆, G_a(0)]∘θ_u`, `M_0[Γ⋆, G_b(0))∘θ_u` and converge in probability to `c_a, c_b` (square ergodic
theorem, `ae_tendsto_latticeSquareAverage_of_assumptionA2`); the closed-set statement on `[c_a - ε, c_b + ε]` and
`ε ↓ 0` give the support; atomlessness rules out `Ψ = c_a` or `c_b` a.s. so the mean is strictly inside. -/
theorem flowLabel_support_mean (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ)
    (ha0 : ∀ i, Measurable fun ω => a0 ω i) (hb0 : ∀ i, Measurable fun ω => b0 ω i)
    (hK0 : Measurable K0)
    (habK : ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (a0 ω) (Gb ω 0) ∧ EndsCCW (Ga ω 0) (b0 ω) (Gb ω 0) ∧
      EndsLT (Gm ω 0) (a0 ω) (b0 ω) ∧ ∀ k : ℕ, 1 ≤ k → K0 ω ≤ k →
        IsGoodRay (Gm ω 0) ω 0 k (a0 ω) ∧ IsGoodRay (Gm ω 0) ω 0 k (b0 ω))
    (Ψ : Config × FlowSpace → ℝ) (hΨm : Measurable Ψ) (_hΨ01 : ∀ p, Ψ p ∈ Icc (0 : ℝ) 1)
    (hΨ : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), FlowAgrees Gm Ga Gb Ψ p) :
    ((ν : Measure (Config × FlowSpace)).map Ψ)
        (Icc (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)
          (∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P))ᶜ = 0 ∧
      (∫ p, Ψ p ∂(ν : Measure (Config × FlowSpace))) ∈
        Ioo (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)
          (∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) := by
  exact flowLabel_support_mean_proof P hP hab hGa hGb hGm hne M hM hΩs L hL νs hνs ν hν a0 b0 K0 ha0 hb0 hK0 habK Ψ hΨm hΨ

end AhlbergHoffman.A2.PartD
