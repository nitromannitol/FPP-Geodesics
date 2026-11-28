/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms3.Psi
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Assembly13
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Concentration.Sandwich
public import AhlbergHoffman.A2.PartD.Route.OmegaStar
public import AhlbergHoffman.A2.PartD.Route.AssemblyE2

/-!
# Non-affinity and the deduction of `C = D` from the steps of the flow label

Exact statements of non-affinity in a corner gap and of the deduction of `C = D`, with three steps of the
flow-label proposition (the common value, the second assertion of clause (a), and the support and mean) as the
first hypotheses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

theorem measure_affine_busemann_eq_zero_of_steps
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
    (P : Measure Config) [IsProbabilityMeasure P]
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
  measure_affine_busemann_eq_zero_of
    (fun P _ hP _ _ hGm => exists_isOmegaStar_proof P hP hGm) P hP hab hGa hGb hne H hHm hH L hL
    (fun {_Gm} hGm M hM {_Ωs} hΩs L hL νs hνs ν hν =>
      exists_flowLabel_of h102 h103 h108 P hP hab hGa hGb hGm hne M hM hΩs L hL νs hνs ν hν)
    (fun {_Gm} hGm => exists_borel_bracketing_rays_proof P hP hab hGa hGb hGm H hHm hH)
    (fun {_Gm} hGm M hM {_Ωs} hΩs L hL B hBm hBH Es hEs Lam hLam l₁ l₂ hEΛ νs hνs ν hν Ψ hΨm hΨa hΨb
        gm gp hgm hgp Kh hKh hbr hpos =>
      measure_flowLabel_interval_eq_one_proof P hP hab hGa hGb hGm hne M hM hΩs H hHm hH L hL B hBm hBH
        Es hEs Lam hLam l₁ l₂ hEΛ νs hνs ν hν Ψ hΨm hΨa hΨb gm gp hgm hgp Kh hKh hbr hpos)

theorem gap_empty_of_forall_busemannLinearTo_of_steps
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
    (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (harb : SlopeCCW a r b)
    (hlin : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) →
      BusemannLinearTo ω g r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x) :=
  gap_empty_of_forall_busemannLinearTo_of13 P hP hab hGa hGb
    (fun hne H hHm hH L hL =>
      measure_affine_busemann_eq_zero_of_steps h102 h103 h108 P hP hab hGa hGb hne H hHm hH L hL)
    μ hμ hr harb hlin

end AhlbergHoffman.A2.PartD
