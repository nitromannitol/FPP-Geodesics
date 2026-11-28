/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms2
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Concentration.ConcLimit

/-!
# The sandwich inequality and the support of the label (exact forms)

From `concLimit_of_chain` and `Route/ExactForms/Forms2`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

variable {Ωs : Set Config}

/-- **The sandwich inequality**: in the setting of the flow-label statement (`ν_{L_m} ⇒ ν`,
`Ψ` with property (a)), with the bracketing data and `δ > 0`, `k ≥ 0`:
`P(E_* ∩ {K_h ≤ k}) ≤ ν(ω ∈ E_*, K_h ≤ k, Ψ ∈ J_δ)`. On `K_h ≤ k`, exact stabilization at `0` and the
cut-order monotonicity of cell masses give `φ_{L_m}(0, e⃗_k(g_-)) ≤ M_0^{L_m}[Γ⋆, end h] ≤ φ_{L_m}(0, e⃗_k(g_+))`; apply the
closed-set statement for weak limits to `ξ_br = (1_{E_*}, 1_{K_h ≤ k}, e⃗_k(g_-), e⃗_k(g_+))` and the closed set `F_sand`,
using the concentration claim for the limsup of the left side; under `ν` both `φ(0, e⃗_k(g_±))` equal `Ψ` a.s.
(property (a)). -/
theorem measure_le_flowLimit_sandwich_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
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
      IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gm ω) ∧ IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gp ω)) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    P (Es ∩ {ω | Kh ω ≤ k}) ≤ (ν : Measure (Config × FlowSpace))
      {p | p.1 ∈ Es ∧ Kh p.1 ≤ k ∧ Ψ p ∈
        Icc ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) - 2 * δ) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) + 2 * δ)} := by
  exact measure_le_flowLimit_sandwich_of_conc P hP hab hGa hGb hGm hΩs M hM H hHm hH L hL B Es hEs Lam l₁ l₂ hEΛ νs hνs ν hν Ψ hΨa gm gp hgm hgp Kh hKh hbr (concLimit_of_chain P hP hab hGa hGb hGm hne M hM H hHm hH B hBm hBH Es hEs Lam hLam l₁ l₂) hδ k

/-- **The support of `μ_Ψ`**: if moreover `P(E_*) > 0` and
`Ψ` is independent of `ω` (property (b): the law of `(ω, Ψ)` is `P ⊗ μ_Ψ`), then
`μ_Ψ([c_a + λ₁ (c_b - c_a), c_a + λ₂ (c_b - c_a)]) = 1` (the sandwich inequality gives `P(E_* ∩ {K_h ≤ k}) μ_Ψ(J_δ) ≥
P(E_* ∩ {K_h ≤ k})`; let `k → ∞` then `δ ↓ 0`; `μ_Ψ` is a probability measure). -/
theorem measure_flowLabel_interval_eq_one_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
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
      IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gm ω) ∧ IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gp ω)) (hpos : 0 < P Es) :
    ((ν : Measure (Config × FlowSpace)).map Ψ)
      (Icc ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P))) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))) = 1 := by
  exact measure_flowLabel_interval_eq_one_of_conc P hP hab hGa hGb hGm hΩs M hM H hHm hH L hL B Es hEs Lam l₁ l₂ hEΛ νs hνs ν hν Ψ hΨm hΨa hΨb gm gp hgm hgp Kh hKh hbr (concLimit_of_chain P hP hab hGa hGb hGm hne M hM H hHm hH B hBm hBH Es hEs Lam hLam l₁ l₂) hpos

end AhlbergHoffman.A2.PartD
