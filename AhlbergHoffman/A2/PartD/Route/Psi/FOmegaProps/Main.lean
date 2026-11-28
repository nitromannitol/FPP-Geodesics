/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Infra.LabelVersion

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartD.Route.Psi.S3S4
public import AhlbergHoffman.A2.PartD.Route.Psi.S11S13
public import AhlbergHoffman.A2.PartC.SectorAux.Basic
public import AhlbergHoffman.A2.PartD.Route.Psi.S16S19.FOmega
public import AhlbergHoffman.A2.PartD.Route.Psi.FOmegaProps.Covariance

/-!
# Properties of `F_ω`, with the bracketing as a hypothesis
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set

namespace AhlbergHoffman.A2.PartD

private theorem fprops_endsLE_of_endsCCW {Ga Gb E E' h g : ℕ → ℤ × ℤ} (hE : Coalesce E E')
    (hm : EndsCCW E' Ga Gb) (hg : EndsCCW Ga g Gb)
    (hhg : EndsCCW Ga h g) : EndsLE E h g := by
  have h1 : EndsCCW E' Ga g := (PartC.endsCCW_interval_split hm hg).1
  have h2 : EndsCCW E' h g := (PartC.endsCCW_interval_split h1 hhg).2
  have hr : ∀ f : ℕ → ℤ × ℤ, Coalesce f f := fun f => ⟨0, 0, fun _ => rfl⟩
  exact (endsLE_congr hE (hr h) (hr g)).2 (Or.inr (Or.inr h2))

/-- **Properties of `F_ω`** with the bracketing (`ae_exists_code_bracket`) as the first hypothesis. -/
theorem fOmegaVersion_properties_of
    (hbr : ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
      {a b : Plane →L[ℝ] ℝ} (_ : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
      (_ : IsCanonicalFamily P Ga a) (_ : IsCanonicalFamily P Gb b)
      (_ : IsCanonicalFamily P Gm (-a)) (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
      (_ : ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
        Q ≠ pathPrefix (Gm ω v) Q.length →
        gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω)),
      ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (h : ℕ → ℤ × ℤ), h ∈ rays ω x → EndsCCW (Ga ω x) h (Gb ω x) →
        (∃ Q : List (ℤ × ℤ), 1 ≤ Q.length ∧ (cyl ω x Q).Nonempty ∧
          Q ≠ pathPrefix (Gm ω x) Q.length ∧ EndsCCW (Ga ω x) (gmax x Q ω) (Gb ω x) ∧
          EndsCCW (Ga ω x) h (gmax x Q ω)) ∧
        (∃ Q : List (ℤ × ℤ), 1 ≤ Q.length ∧ (cyl ω x Q).Nonempty ∧
          Q ≠ pathPrefix (Gm ω x) Q.length ∧ EndsCCW (Ga ω x) (gmax x Q ω) (Gb ω x) ∧
          EndsCCW (Ga ω x) (gmax x Q ω) h))
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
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
  have mcoord : ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}, Measurable G →
      ∀ x k, Measurable fun ω => G ω x k := fun hG x k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hG)
  have hGm0 := hGm
  obtain ⟨⟨hGmM, -, hGmcov, hGmc⟩, -⟩ := hGm0
  refine ⟨fun ω h => fOmegaVersion_mem_Icc κ gmax Ga Gb Gm ω h,
    measurable_fOmegaVersion κ gmax hgm (mcoord hGa.1.1) (mcoord hGb.1.1) (mcoord hGmM),
    ae_fOmegaVersion_latticeShift P hP hGa hGb hGm gmax hgmax κ hκcov,
    Eventually.of_forall fun ω h h' _ _ hc => fOmegaVersion_congr_coalesce κ gmax Ga Gb Gm ω hc, ?_, ?_⟩
  · filter_upwards [hbr P hP hab hGa hGb hGm gmax hgmax, ae_endsCCW_neg_left_gap P hP hab hGa hGb hGm,
      hgmax, hGmc] with ω hbk hneg hmx hc
    intro x x' h h' hh hhJ hh' hh'J hle
    obtain ⟨⟨Q, h1, h2, h3, h4, h5⟩, -⟩ := hbk x' h' hh' hh'J
    have hgx : gmax x' Q ω ∈ rays ω x' := (hmx x' Q h2 h3).1.1
    have hgJ : EndsCCW (Ga ω x') (gmax x' Q ω) (Gb ω x') := h4
    exact fOmegaVersion_mono κ gmax Ga Gb Gm ω hle ⟨x', Q, h1, h2, h3, h4,
      fprops_endsLE_of_endsCCW (hc 0 x') (hneg x') hgJ h5⟩
  · filter_upwards [ae_isMetricConfig P hP, hκgood, hgmax] with ω hω hgood hmx
    intro u k g hk hg hgJ
    exact fOmegaVersion_eq_phiMeanVersion_of_isGoodRay hω hgood hmx hk hg hgJ

end AhlbergHoffman.A2.PartD
