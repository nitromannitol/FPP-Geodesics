/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Infra.LabelVersion
public import AhlbergHoffman.A2.PartD.Route.CodedRays
public import AhlbergHoffman.A2.PartD.Route.CylinderMax
public import AhlbergHoffman.A2.PartD.Route.Psi.S3S4
public import AhlbergHoffman.A2.PartD.Route.Psi.S16S19.Collapse
public import AhlbergHoffman.A2.PartD.Route.Psi.Bracketing.Geometry
public import AhlbergHoffman.A2.PartD.Route.Psi.Collapse.Label

/-!
# The common value `Ψ`

Pairwise collapse gives equal flow values on all good rays of `𝒪_J` at all roots `ν`-almost surely; the
label is then the common value, and its mean is `α` because the inner `κ(ω)`-integral is `Φ_ω(0, g)`
for a good ray `g ∈ 𝒪_J(0)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD

theorem exists_flowLabel_of_collapse_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (ν : ProbabilityMeasure (Config × FlowSpace))
    (κ : Kernel Config FlowSpace) [IsMarkovKernel κ]
    (hκν : (ν : Measure (Config × FlowSpace)) = P.compProd κ)
    (hκgood : ∀ᵐ ω ∂P, ∀ᵐ φ ∂(κ ω), StabGood Gm (ω, φ))
    (α : ℝ)
    (hα : ∀ᵐ ω ∂P, ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k → IsGoodRay (Gm ω u) ω u k g →
      EndsCCW (Ga ω u) g (Gb ω u) → ∀ hd : ∀ᵐ φ ∂(κ ω), ∃ y, IsPsiLimit φ u g y, phiMean κ ω u g hd = α) :
    ∃ Ψ : Config × FlowSpace → ℝ, Measurable Ψ ∧ (∀ p, Ψ p ∈ Icc (0 : ℝ) 1) ∧
      (∀ z : ℤ × ℤ, (fun p => Ψ (latticeShift z p.1, flowShift z p.2)) =ᵐ[(ν : Measure (Config × FlowSpace))] Ψ) ∧
      (∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), FlowAgrees Gm Ga Gb Ψ p) ∧
      ∫ p, Ψ p ∂(ν : Measure (Config × FlowSpace)) = α := by
  obtain ⟨gmax, hgm, hgmax⟩ := exists_measurable_cylMax_proof P hP hGm
  have hα' : ∀ᵐ ω ∂P, ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k → IsGoodRay (Gm ω u) ω u k g →
      EndsCCW (Ga ω u) g (Gb ω u) → phiMeanVersion κ ω u g = α := by
    filter_upwards [hα, hκgood] with ω h1 h2 u k g hk hg hJ
    exact h1 u k g hk hg hJ (ae_exists_isPsiLimit_of_stabGood h2 hk hg)
  have hpair := ae_flowValue_eq_of_phiMeanVersion_eq P hP hGa hGb hGm gmax hgm hgmax ν κ hκν hκgood α hα'
  have hνP : (ν : Measure (Config × FlowSpace)).map Prod.fst = P := by
    rw [hκν]; exact Measure.fst_compProd P κ
  have hstab : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k →
      IsGoodRay (Gm p.1 u) p.1 u k g → EndsCCW (Ga p.1 u) g (Gb p.1 u) → ∀ n, k ≤ n →
        step1FlowAt p.2 u (g (n - 1), g n) = step1FlowAt p.2 u (g (k - 1), g k) := by
    filter_upwards [hpair] with p hp u k g hk hg hJ n hkn
    have hgn : IsGoodRay (Gm p.1 u) p.1 u n g := by
      refine ⟨hg.1, fun h => hg.2.1 (codedRays_pathPrefix_take hkn h), fun g' hg' => hg.2.2 g' ?_⟩
      exact codedRays_mem_cyl_of_pathPrefix (mem_cyl_pathPrefix hg.1 k) (by rw [length_pathPrefix]; exact hkn)
        hg'
    exact hp u u n k g g (hk.trans hkn) hk hgn hJ hg hJ
  obtain ⟨Ψ, hΨm, hΨ01, hinv, hag, hlab⟩ := exists_flowLabel_of_pairwise_stab P hP hab hGa hGb hGm hne gmax hgm
    hgmax ν hνP hstab hpair
  refine ⟨Ψ, hΨm, hΨ01, hinv, hag, ?_⟩
  have hcode : ∀ᵐ ω ∂P, ∃ Q : List (ℤ × ℤ), 1 ≤ Q.length ∧ (cyl ω 0 Q).Nonempty ∧
      Q ≠ pathPrefix (Gm ω 0) Q.length ∧ EndsCCW (Ga ω 0) (gmax 0 Q ω) (Gb ω 0) := by
    filter_upwards [ae_exists_code_bracket P hP hab hGa hGb hGm gmax hgmax, hne] with ω hbr hn
    obtain ⟨h, hh, hJh⟩ := hn 0
    obtain ⟨Q, h1, h2, h3, h4, -⟩ := (hbr 0 h hh hJh).1
    exact ⟨Q, h1, h2, h3, h4⟩
  have hlabκ : ∀ᵐ ω ∂P, ∀ᵐ φ ∂(κ ω), ∀ (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k →
      IsGoodRay (Gm ω 0) ω 0 k g → EndsCCW (Ga ω 0) g (Gb ω 0) →
        Ψ (ω, φ) = step1FlowAt φ 0 (g (k - 1), g k) := by
    rw [hκν] at hlab
    exact Measure.ae_ae_of_ae_compProd hlab
  have hmean : ∀ᵐ ω ∂P, ∫ φ, Ψ (ω, φ) ∂(κ ω) = α := by
    filter_upwards [hlabκ, hκgood, hα', hcode, hgmax] with ω h1 h2 h3 ⟨Q, hQ1, hQ2, hQ3, hQ4⟩ h5
    obtain ⟨m1, m2⟩ := h5 0 Q hQ2 hQ3
    have hg := isGoodRay_of_isMax hQ3 m1 m2
    rw [← h3 0 Q.length _ hQ1 hg hQ4]
    unfold phiMeanVersion
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with φ hφ hst
    rw [psiVersion_eq_flowValue_of_stabGood hst hQ1 hg]
    exact hφ Q.length _ hQ1 hg hQ4
  have hint : Integrable Ψ (ν : Measure (Config × FlowSpace)) :=
    Integrable.of_bound hΨm.aestronglyMeasurable 1
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hΨ01 p).1]
        exact (hΨ01 p).2)
  rw [hκν] at hint ⊢
  rw [Measure.integral_compProd hint]
  rw [integral_congr_ae hmean]
  simp

end AhlbergHoffman.A2.PartD
