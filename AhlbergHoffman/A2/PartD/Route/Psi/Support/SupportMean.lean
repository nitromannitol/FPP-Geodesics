/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.Psi.Support.Support
public import AhlbergHoffman.A2.PartD.Route.Psi.LabelPortmanteau

/-!
# Support and mean of the flow label
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace AhlbergHoffman.A2.PartD

theorem flowLabel_support_mean_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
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
    (Ψ : Config × FlowSpace → ℝ) (hΨm : Measurable Ψ)
    (hΨ : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), FlowAgrees Gm Ga Gb Ψ p) :
    ((ν : Measure (Config × FlowSpace)).map Ψ)
        (Icc (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)
          (∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P))ᶜ = 0 ∧
      (∫ p, Ψ p ∂(ν : Measure (Config × FlowSpace))) ∈
        Ioo (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)
          (∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) := by
  have hsupp := flowLabel_support P hP hab hGa hGb hGm hne M hM hΩs L hL νs hνs ν hν Ψ hΨm hΨ
  refine ⟨hsupp, integral_mem_Ioo_of_noAtoms _ hΨm hsupp ?_⟩
  have hna := noAtoms_flowLabel_proof P hP hGm M hM hΩs L νs hνs ν hν a0 b0 K0
    ha0 hb0 hK0 habK Ψ hΨm hΨ
  exact fun x => hna.measure_singleton x

end AhlbergHoffman.A2.PartD
