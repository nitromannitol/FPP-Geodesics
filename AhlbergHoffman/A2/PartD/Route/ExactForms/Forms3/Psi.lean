/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.CylinderMax
public import AhlbergHoffman.A2.PartD.Route.AssemblyCutCylinder
public import AhlbergHoffman.A2.PartD.Route.AssemblyE2
public import AhlbergHoffman.A2.PartD.Route.Psi.Step1.Main
public import AhlbergHoffman.A2.PartD.Route.Psi.Step2Kernel.Kernel
public import AhlbergHoffman.A2.PartD.Route.Psi.Step4.NoAtoms
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms2

/-!
# Assembly of the flow label (`exists_flowLabel_proof`) from its steps

Three steps (the common value, the second assertion of clause (a), and the support and mean) enter as the first
three hypotheses of `exists_flowLabel_of`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

theorem exists_flowLabel_of
    (h102 : ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
          {a b : Plane →L[ℝ] ℝ} (_ : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
          (_ : IsCanonicalFamily P Ga a) (_ : IsCanonicalFamily P Gb b) (_ : IsCanonicalFamily P Gm (-a))
          (_ : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
          (ν : ProbabilityMeasure (Config × FlowSpace))
          (κ : Kernel Config FlowSpace) [IsMarkovKernel κ]
          (_ : (ν : Measure (Config × FlowSpace)) = P.compProd κ)
          (_ : ∀ᵐ ω ∂P, ∀ᵐ φ ∂(κ ω), StabGood Gm (ω, φ))
          (α : ℝ)
          (_ : ∀ᵐ ω ∂P, ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k → IsGoodRay (Gm ω u) ω u k g →
            EndsCCW (Ga ω u) g (Gb ω u) → ∀ hd : ∀ᵐ φ ∂(κ ω), ∃ y, IsPsiLimit φ u g y, phiMean κ ω u g hd = α),
      ∃ Ψ : Config × FlowSpace → ℝ, Measurable Ψ ∧ (∀ p, Ψ p ∈ Icc (0 : ℝ) 1) ∧
            (∀ z : ℤ × ℤ, (fun p => Ψ (latticeShift z p.1, flowShift z p.2)) =ᵐ[(ν : Measure (Config × FlowSpace))] Ψ) ∧
            (∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), FlowAgrees Gm Ga Gb Ψ p) ∧
            ∫ p, Ψ p ∂(ν : Measure (Config × FlowSpace)) = α)
    (h103 : ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
          {a b : Plane →L[ℝ] ℝ} (_ : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
          (_ : IsCanonicalFamily P Ga a) (_ : IsCanonicalFamily P Gb b) (_ : IsCanonicalFamily P Gm (-a))
          (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
          (_ : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
          {Ωs : Set Config} (_ : IsOmegaStar P Gm Ωs)
          (L : ℕ → ℕ) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
          (_ : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
          (ν : ProbabilityMeasure (Config × FlowSpace)) (_ : Tendsto νs atTop (𝓝 ν))
          (Ψ : Config × FlowSpace → ℝ)
          (_ : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), FlowAgrees Gm Ga Gb Ψ p),
      ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays p.1 u →
            EndsCCW (Ga p.1 u) g (Gb p.1 u) → ∀ n : ℕ, pathPrefix g n ≠ pathPrefix (Gm p.1 u) n →
              pathPrefix g n ≠ pathPrefix (Ga p.1 u) n → pathPrefix g n ≠ pathPrefix (Gb p.1 u) n →
                ∀ e : DirEdge, e.1 = (g (n - 1), g n) → (p.2 u e : ℝ) = Ψ p)
    (h108 : ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
          {a b : Plane →L[ℝ] ℝ} (_ : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
          (_ : IsCanonicalFamily P Ga a) (_ : IsCanonicalFamily P Gb b) (_ : IsCanonicalFamily P Gm (-a))
          (_ : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
          (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
          (_ : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
          {Ωs : Set Config} (_ : IsOmegaStar P Gm Ωs)
          (L : ℕ → ℕ) (_ : Tendsto L atTop atTop) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
          (_ : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
          (ν : ProbabilityMeasure (Config × FlowSpace)) (_ : Tendsto νs atTop (𝓝 ν))
          (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ)
          (_ : ∀ i, Measurable fun ω => a0 ω i) (_ : ∀ i, Measurable fun ω => b0 ω i)
          (_ : Measurable K0)
          (_ : ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (a0 ω) (Gb ω 0) ∧ EndsCCW (Ga ω 0) (b0 ω) (Gb ω 0) ∧
            EndsLT (Gm ω 0) (a0 ω) (b0 ω) ∧ ∀ k : ℕ, 1 ≤ k → K0 ω ≤ k →
              IsGoodRay (Gm ω 0) ω 0 k (a0 ω) ∧ IsGoodRay (Gm ω 0) ω 0 k (b0 ω))
          (Ψ : Config × FlowSpace → ℝ) (_ : Measurable Ψ)
          (_ : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), FlowAgrees Gm Ga Gb Ψ p),
      ((ν : Measure (Config × FlowSpace)).map Ψ)
              (Icc (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)
                (∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P))ᶜ = 0 ∧
            (∫ p, Ψ p ∂(ν : Measure (Config × FlowSpace))) ∈
              Ioo (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)
                (∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P))
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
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
  obtain ⟨gmax, hgm, hgmax⟩ := exists_measurable_cylMax_proof P hP hGm
  have hstat := flowLimit_stationary_marginal_proof P hP hGm M hM hΩs L νs hνs ν hν
  obtain ⟨κ, hκm, hκν, hκcov, hκgood⟩ :=
    exists_flowKernel_proof P hP hGm M hM hΩs L hL νs hνs ν hν
  obtain ⟨F, hF01, hFm, -, hFcov, hFtail, hFmono, hFgood⟩ :=
    fOmega_properties_proof P hP hab hGa hGb hGm gmax hgm hgmax κ hκcov hκgood
  obtain ⟨α, -, hαF⟩ := exists_const_of_sublevel_classes_proof P hP hab hGa hGb hGm hne F hF01 hFm
    hFcov hFtail hFmono
  have hα : ∀ᵐ ω ∂P, ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k → IsGoodRay (Gm ω u) ω u k g →
      EndsCCW (Ga ω u) g (Gb ω u) → ∀ hd : ∀ᵐ φ ∂(κ ω), ∃ y, IsPsiLimit φ u g y,
        phiMean κ ω u g hd = α := by
    filter_upwards [hFgood, hαF] with ω h1 h2 u k g hk hg hgJ hd
    rw [← h1 u k g hk hg hgJ hd]
    exact h2 u g hg.1 hgJ
  obtain ⟨Ψ, hΨm, hΨ01, hΨinv, hΨ, -⟩ :=
    h102 P hP hab hGa hGb hGm hne ν κ hκν hκgood α hα
  have h3 := h103 P hP hab hGa hGb hGm M hM hΩs L νs hνs ν hν Ψ hΨ
  have h4 := map_pair_flowLabel_eq_prod_proof P hP hGm M hM hΩs L νs hνs ν hν Ψ hΨm hΨinv
  obtain ⟨a0, b0, K0, ha0, hb0, hK0, habK⟩ := exists_firstTwoCodedRays_proof P hP hab hGa hGb hGm hne
  have h5 := noAtoms_flowLabel_proof P hP hGm M hM hΩs L νs hνs ν hν a0 b0 K0 ha0 hb0
    hK0 habK Ψ hΨm hΨ
  have h6 := h108 P hP hab hGa hGb hGm hne M hM hΩs L hL νs hνs ν hν a0 b0 K0 ha0 hb0 hK0 habK Ψ hΨm
    hΨ
  exact ⟨hstat, Ψ, hΨm, hΨ01, hΨinv, hΨ, h3, h4, h6.1, h6.2, fun x => h5.measure_singleton x⟩

end AhlbergHoffman.A2.PartD
