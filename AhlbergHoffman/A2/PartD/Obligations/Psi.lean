/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms4

/-!
# The invariant flow label `Ψ`

The label is stated through its properties: clause (a) on `k`-good rays and on all rays of `𝒪_J` past their forks
with `G_{-a}, G_a, G_b`, clause (b) as the product form of the joint law of `(ω, Ψ)`, clause (c) on the law
`μ_Ψ`. Here `c_a = E[M_0[Γ⋆, G_a(0)]]` and `c_b = E[M_0[Γ⋆, G_b(0))]`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- **The invariant flow label**: under A2, let `J = (a, b)` be
a component of `𝒮 \ D` whose `𝒪_J` is almost surely nonempty at every root, `G_a, G_b, G_{-a}` canonical families
(the cut `Γ⋆ = end(G_{-a})`), `M` an equal-splitting family, `Ω_*` an event for `G_{-a}` (`IsOmegaStar`) and
`ν_{L_m} ⇒ ν` weakly along `L_m → ∞` (`νs m` is the flow law `ν_{L_m}` for `Ω_*`, which is defined: its flow map
is almost everywhere measurable). Then `ν` is `ℤ²`-stationary with `Ω`-marginal `P`, and there is a Borel
`Ψ : Ω × Y → [0, 1]`, invariant `ν`-almost surely under the joint shifts, such that `ν`-almost surely:
(a) for every root `u`, every `k`-good ray `g ∈ 𝒪_J(u)` (cut ray `G_{-a}(u)`) and every `n ≥ k`,
`φ(u, e⃗_n(g)) = Ψ`; and for every ray `g ∈ 𝒪_J(u)` and every `n` with `g[0, n]` different from the `n`-step
prefixes of `G_{-a}(u), G_a(u), G_b(u)` (`n ≥ n_J(u, g)`), `φ(u, e⃗_n(g)) = Ψ`;
(b) `Ψ` is independent of `ω`: the law of `(ω, Ψ)` under `ν` is `P ⊗ μ_Ψ`;
(c) `μ_Ψ = ν(Ψ ∈ ·)` is carried by `[c_a, c_b]`, has mean `α_J ∈ (c_a, c_b)`, and has no atoms. -/
theorem exists_flowLabel (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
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
      ∀ x : ℝ, ((ν : Measure (Config × FlowSpace)).map Ψ) {x} = 0 := by
  exact exists_flowLabel_proof P hP hab hGa hGb hGm hne M hM hΩs L hL νs hνs ν hν

end AhlbergHoffman.A2.PartD
