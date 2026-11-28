/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.NonAffineTail
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Concentration.ConcLimit

/-!
# The concentration claim (exact forms)

From `concLimit_of_chain` and the `_of` variants of `Route/NonAffineTail`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

/-- **Concentration, upper side**: under the standing
data and the affine estimate on `E_*` (`Λ ∈ [λ₁, λ₂]`), for every `δ > 0`,
`(P ⊗ Unif(K_{L_m}))(ω ∈ E_*, M_0^{L_m}[Γ⋆, end h] > c_a + λ₂ (c_b - c_a) + 2δ) → 0`. Otherwise
`q_m ≥ q_* > 0` along a subsequence; a further subsequence with a weak limit, its stationarity, the calibrated
cocycle, the order of the limit graph, the slope of the limit cocycle, the disintegration over the slope, the mean
slope and the flow identity in the mixture, and the limit of the mean cut mass give
`lim_m q_m⁻¹ E[1_{E_{**,m}} M_0^{L_m}] = c_a + λ̄ (c_b - c_a) ≤ c_a + λ₂ (c_b - c_a)`, contradicting the
pointwise lower bound `> c_a + λ₂ (c_b - c_a) + 2δ` on `E_{**,m}`. -/
theorem tendsto_measure_cellMass_gt_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
    (l₁ l₂ : ℝ)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m => (P.prod (uniformBox (L m)))
      {p | p.1 ∈ Es ∧ (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) + 2 * δ <
        cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0)}) atTop (𝓝 0) := by
  exact tendsto_measure_cellMass_gt_of P hP hGm M hM H hHm L hL B Es hEs Lam l₁ l₂ hEΛ (concLimit_of_chain P hP hab hGa hGb hGm hne M hM H hHm hH B hBm hBH Es hEs Lam hLam l₁ l₂) hδ

/-- **Concentration, lower side**: the symmetric lower event, treated
identically: the same for `M_0^{L_m}[Γ⋆, end h] < c_a + λ₁ (c_b - c_a) - 2δ` (the limit `c_a + λ̄ (c_b - c_a) ≥
c_a + λ₁ (c_b - c_a)` contradicts the pointwise upper bound). -/
theorem tendsto_measure_cellMass_lt_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
    (l₁ l₂ : ℝ)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m => (P.prod (uniformBox (L m)))
      {p | p.1 ∈ Es ∧ cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0) <
        (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) - 2 * δ}) atTop (𝓝 0) := by
  exact tendsto_measure_cellMass_lt_of P hP hGm M hM H hHm L hL B Es hEs Lam l₁ l₂ hEΛ (concLimit_of_chain P hP hab hGa hGb hGm hne M hM H hHm hH B hBm hBH Es hEs Lam hLam l₁ l₂) hδ

/-- **The concentration claim**: `(P ⊗ Unif(K_{L_m}))(ω ∈ E_*, M_0^{L_m}[Γ⋆, end h] ∉ J_δ)
→ 0` with `J_δ = [c_a + λ₁ (c_b - c_a) - 2δ, c_a + λ₂ (c_b - c_a) + 2δ]` (upper and lower sides, union bound). -/
theorem tendsto_measure_cellMass_notMem_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
    (l₁ l₂ : ℝ)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m => (P.prod (uniformBox (L m)))
      {p | p.1 ∈ Es ∧ cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0) ∉
        Icc ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) - 2 * δ) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)) + 2 * δ)}) atTop (𝓝 0) := by
  exact tendsto_measure_cellMass_notMem_of P hP hGm M hM H hHm L hL B Es hEs Lam l₁ l₂ hEΛ (concLimit_of_chain P hP hab hGa hGb hGm hne M hM H hHm hH B hBm hBH Es hEs Lam hLam l₁ l₂) hδ

end AhlbergHoffman.A2.PartD
