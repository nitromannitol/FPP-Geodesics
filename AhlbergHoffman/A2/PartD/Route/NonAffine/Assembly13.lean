/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.NonAffineBorel
public import AhlbergHoffman.A2.PartD.Route.SplitFamily
public import AhlbergHoffman.A2.PartD.Route.AssemblyCutCylinder
public import AhlbergHoffman.A2.PartD.Route.AssemblyE2
public import AhlbergHoffman.A2.PartD.Route.LimitSelection
public import AhlbergHoffman.A2.PartC.Expectation.ExteriorRay
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA

/-!
# Assembly of non-affinity in a corner gap, modulo the flow label, the bracketing rays and the support of the label
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

theorem measure_affine_busemann_eq_zero_of
    (h144 : ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
      {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ},
      IsCanonicalFamily P Gm r → ∃ Ωs : Set Config, IsOmegaStar P Gm Ωs) (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0))
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    -- the flow label (`exists_flowLabel_proof`), at the present `P, a, b, Ga, Gb`
    (hD44 : ∀ {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_ : IsCanonicalFamily P Gm (-a))
      (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
      (_ : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
      {Ωs : Set Config} (_ : IsOmegaStar P Gm Ωs)
      (L : ℕ → ℕ) (_ : Tendsto L atTop atTop) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
      (_ : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
      (ν : ProbabilityMeasure (Config × FlowSpace)) (_ : Tendsto νs atTop (𝓝 ν)),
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
        ∀ x : ℝ, ((ν : Measure (Config × FlowSpace)).map Ψ) {x} = 0)
    -- the bracketing rays (`exists_borel_bracketing_rays_proof`)
    (hD140 : ∀ {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_ : IsCanonicalFamily P Gm (-a)),
      ∃ (gm gp : Config → ℕ → ℤ × ℤ) (Kh : Config → ℕ), (∀ k, Measurable fun ω => gm ω k) ∧
        (∀ k, Measurable fun ω => gp ω k) ∧ Measurable Kh ∧
        ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (gm ω) (H ω 0) ∧ EndsCCW (H ω 0) (gp ω) (Gb ω 0) ∧
          IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gm ω) ∧ IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gp ω))
    -- the support of the label (`measure_flowLabel_interval_eq_one_proof`)
    (hD142 : ∀ {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_ : IsCanonicalFamily P Gm (-a))
      (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
      (_ : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
      {Ωs : Set Config} (_ : IsOmegaStar P Gm Ωs)
      (L : ℕ → ℕ) (_ : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
      (_ : ∀ x y, Measurable fun ω => B ω x y)
      (_ : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (_ : MeasurableSet Es)
      (Lam : Config → ℝ) (_ : Measurable Lam) (l₁ l₂ : ℝ)
      (_ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
        Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
          |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0))
      (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
      (_ : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
      (ν : ProbabilityMeasure (Config × FlowSpace)) (_ : Tendsto νs atTop (𝓝 ν))
      (Ψ : Config × FlowSpace → ℝ) (_ : Measurable Ψ)
      (_ : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ),
        IsGoodRay (Gm p.1 u) p.1 u k g → EndsCCW (Ga p.1 u) g (Gb p.1 u) → ∀ n, k ≤ n →
          ∀ e : DirEdge, e.1 = (g (n - 1), g n) → (p.2 u e : ℝ) = Ψ p)
      (_ : (ν : Measure (Config × FlowSpace)).map (fun p => (p.1, Ψ p)) =
        P.prod ((ν : Measure (Config × FlowSpace)).map Ψ))
      (gm gp : Config → ℕ → ℤ × ℤ) (_ : ∀ k, Measurable fun ω => gm ω k)
      (_ : ∀ k, Measurable fun ω => gp ω k) (Kh : Config → ℕ) (_ : Measurable Kh)
      (_ : ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (gm ω) (H ω 0) ∧ EndsCCW (H ω 0) (gp ω) (Gb ω 0) ∧
        IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gm ω) ∧ IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gp ω))
      (_ : 0 < P Es),
      ((ν : Measure (Config × FlowSpace)).map Ψ)
        (Icc ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₁ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P))) ((∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P) + l₂ * ((∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - (∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P)))) = 1) :
    P {ω | ∃ Λ ∈ Icc (0 : ℝ) 1, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (H ω 0) B ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B 0 z - a (toPlane z) - Λ * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)} = 0 := by
  -- the cut family `G_{-a}` (two quarter turns) and an equal-splitting family
  have hnegD : -a ∈ slopeSet P := by
    refine PartC.expectationExt_neg_mem_slopeSet P
      (fun hr => PartA.exists_mem_slopeSet_planeRot P hP hr) ?_
    rw [neg_neg]
    exact hab.1
  obtain ⟨Gm, hGm⟩ := hnegD
  obtain ⟨Ωs, hΩs⟩ := h144 P hP hGm
  obtain ⟨M, hM⟩ := exists_splitFamily_proof
  -- a vector `w₀ ∈ K_3` with `Δ_J(w₀) > 0`
  obtain ⟨w₀, hw₀, hΔw₀⟩ : ∃ w₀ ∈ boxFinset 3, 0 < (b - a) (toPlane w₀) := by
    have hba : b - a ≠ 0 := sub_ne_zero.2 hab.2.2.1.symm
    have e0 : (Convex.e0 : Plane) = toPlane (1, 0) := by ext i; fin_cases i <;> simp [toPlane]
    have e1 : (Convex.e1 : Plane) = toPlane (0, 1) := by ext i; fin_cases i <;> simp [toPlane]
    have hneg : ∀ z : ℤ × ℤ, (b - a) (toPlane (-z)) = -(b - a) (toPlane z) := by
      intro z
      have : toPlane (-z) = -toPlane z := by ext i; fin_cases i <;> simp [toPlane]
      rw [this, map_neg]
    have hmem : ∀ z : ℤ × ℤ, (z = (1, 0) ∨ z = (0, 1) ∨ z = -(1, 0) ∨ z = -(0, 1)) →
        z ∈ boxFinset 3 := by
      rintro z (rfl | rfl | rfl | rfl) <;> simp [boxFinset]
    by_cases h1 : (b - a) (toPlane (1, 0)) = 0
    · have h2 : (b - a) (toPlane (0, 1)) ≠ 0 := by
        intro h2
        apply hba
        rw [R418.eq_linearOfPair (b - a), e0, e1, h1, h2]
        ext v
        simp [R418.linearOfPair_apply]
      rcases lt_or_gt_of_ne h2 with h | h
      · exact ⟨-(0, 1), hmem _ (Or.inr (Or.inr (Or.inr rfl))), by rw [hneg]; linarith⟩
      · exact ⟨(0, 1), hmem _ (Or.inr (Or.inl rfl)), h⟩
    · rcases lt_or_gt_of_ne h1 with h | h
      · exact ⟨-(1, 0), hmem _ (Or.inr (Or.inr (Or.inl rfl))), by rw [hneg]; linarith⟩
      · exact ⟨(1, 0), hmem _ (Or.inl rfl), h⟩
  -- the affine event is Borel and carries `busemannVersion`, `affineLambda`
  change P (affineEvent a b H L) = 0
  obtain ⟨hAm, hAprop⟩ := measurableSet_affineEvent_proof a b H hHm L hL w₀ hw₀ hΔw₀
  by_contra hApos
  have hApos' : 0 < P (affineEvent a b H L) := pos_iff_ne_zero.2 hApos
  set B := busemannVersion H with hBdef
  have hBm : ∀ x y, Measurable fun ω => B ω x y := fun x y => measurable_busemannVersion_proof H hHm x y
  have hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω) := by
    filter_upwards [hH] with ω h using isBusemann_busemannVersion_proof H (h.1.1 0)
  set Lam := affineLambda a b H L w₀ hL hΔw₀ with hLamdef
  have hLam : Measurable Lam := measurable_affineLambda_proof a b H hHm L hL w₀ hΔw₀
  -- a weak limit `ν` of the flow laws along a subsequence and the label `Ψ`
  obtain ⟨φ, hφ, νs, ν, hνs, hν⟩ := exists_subseq_flowLaw_tendsto_proof P hP hGm M hM hΩs L
  have hLφ : Tendsto (fun m => L (φ m)) atTop atTop := hL.comp hφ.tendsto_atTop
  obtain ⟨-, Ψ, hΨm, -, -, hΨa, -, hΨb, -, -, hΨat⟩ := hD44 hGm M hM hΩs
    (fun m => L (φ m)) hLφ νs hνs ν hν
  -- `c_a < c_b`, the scale `η` and the window
  obtain ⟨hgapeq, hgappos⟩ := integral_cutMass_gap_proof P hP hab hGa hGb hGm hne M hM
  set ca := ∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P with hca
  set cb := ∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P with hcb
  have hΔ : 0 < cb - ca := hgapeq ▸ hgappos
  obtain ⟨η, hη, hηI⟩ := exists_eta_measure_Icc_le_proof ((ν : Measure (Config × FlowSpace)).map Ψ)
    hΨat hΔ
  obtain ⟨l₁, l₂, -, -, -, hw, hEpos⟩ := exists_lambda_window_proof P (affineEvent a b H L) hApos'
    Lam (fun ω hω => (hAprop ω hω).2.1) hη
  set Es := affineEvent a b H L ∩ Lam ⁻¹' Icc l₁ l₂ with hEsdef
  have hEs : MeasurableSet Es := hAm.inter (hLam measurableSet_Icc)
  have hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L (φ m)) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L (φ m) : ℝ)) atTop (𝓝 0) :=
    fun ω hω => ⟨hω.2, ((hAprop ω hω.1).2.2).comp hφ.tendsto_atTop⟩
  -- bracketing rays and the sandwich limit
  obtain ⟨gm, gp, Kh, hgm, hgp, hKh, hbr⟩ := hD140 hGm
  have hone := hD142 hGm M hM hΩs
    (fun m => L (φ m)) hLφ B hBm hBH Es hEs Lam hLam l₁ l₂ hEΛ νs hνs ν hν Ψ hΨm hΨa hΨb
    gm gp hgm hgp Kh hKh hbr hEpos
  -- against the scale `η`: the window has `μ_Ψ`-mass at most `1/2`
  have hle := hηI (ca + l₁ * (cb - ca)) (ca + l₂ * (cb - ca)) (by
    have := mul_le_mul_of_nonneg_right hw hΔ.le
    nlinarith)
  rw [hone] at hle
  norm_num at hle

end AhlbergHoffman.A2.PartD
