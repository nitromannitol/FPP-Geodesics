/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Infra.LabelVersion

public import AhlbergHoffman.A2.PartD.Infra.FlowValue

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartD.Route.Psi.S3S4
public import AhlbergHoffman.A2.PartD.Route.Psi.S6S9
public import AhlbergHoffman.A2.PartD.Route.Psi.Measurability
public import AhlbergHoffman.A2.PartD.Route.Psi.S11S13

/-!
# Pairwise collapse of the flow values
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set

namespace AhlbergHoffman.A2.PartD

private theorem s19_measurable_flowValue (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (n : ℕ) :
    Measurable fun φ : FlowSpace => (step1FlowAt φ u (g (n - 1), g n)) :=
  s11_measurable_flowValue_comp (F := fun φ : FlowSpace => φ) (G := fun _ => g) measurable_id
    (fun _ => measurable_const) u n

private theorem s19_integrable_flowValue (μ : Measure FlowSpace) [IsFiniteMeasure μ] (u : ℤ × ℤ)
    (g : ℕ → ℤ × ℤ) (n : ℕ) : Integrable (fun φ => (step1FlowAt φ u (g (n - 1), g n))) μ :=
  Integrable.of_bound (s19_measurable_flowValue u g n).aestronglyMeasurable 1
    (Eventually.of_forall fun φ => by
      have := flowValue_mem_Icc φ u g n
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]
      exact this.2)

private theorem s19_endsLE_of_endsLT {E g h : ℕ → ℤ × ℤ} (H : EndsLT E g h) : EndsLE E g h := by
  rcases H with ⟨h1, -⟩ | h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

/-- The core of pairwise collapse at a fixed configuration. -/
private theorem s19_core {κ : Kernel Config FlowSpace} [IsMarkovKernel κ]
    {Gm Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config} {α : ℝ}
    (hgood : ∀ᵐ φ ∂(κ ω), StabGood Gm (ω, φ))
    (hα : ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k → IsGoodRay (Gm ω u) ω u k g →
      EndsCCW (Ga ω u) g (Gb ω u) → phiMeanVersion κ ω u g = α)
    {u v : ℤ × ℤ} {k k' : ℕ} {g g' : ℕ → ℤ × ℤ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hg : IsGoodRay (Gm ω u) ω u k g) (hg' : IsGoodRay (Gm ω v) ω v k' g')
    (hJ : EndsCCW (Ga ω u) g (Gb ω u)) (hJ' : EndsCCW (Ga ω v) g' (Gb ω v))
    (hle : EndsLE (Gm ω 0) g g') :
    ∀ᵐ φ ∂(κ ω), (step1FlowAt φ u (g (k - 1), g k)) = (step1FlowAt φ v (g' (k' - 1), g' k')) := by
  have hmean : ∀ {w : ℤ × ℤ} {j : ℕ} {h : ℕ → ℤ × ℤ}, 1 ≤ j → IsGoodRay (Gm ω w) ω w j h →
      EndsCCW (Ga ω w) h (Gb ω w) → ∫ φ, (step1FlowAt φ w (h (j - 1), h j)) ∂(κ ω) = α := by
    intro w j h hj hh hJh
    rw [← hα w j h hj hh hJh]
    unfold phiMeanVersion
    refine integral_congr_ae ?_
    filter_upwards [hgood] with φ hφ
    exact (psiVersion_eq_flowValue_of_stabGood hφ hj hh).symm
  have hle' : ∀ᵐ φ ∂(κ ω), (step1FlowAt φ u (g (k - 1), g k)) ≤ (step1FlowAt φ v (g' (k' - 1), g' k')) := by
    filter_upwards [hgood] with φ hφ
    exact hφ.flowValue_le hk hk' hg hg' hle
  have h0 : (0 : FlowSpace → ℝ) ≤ᵐ[κ ω] fun φ => (step1FlowAt φ v (g' (k' - 1), g' k')) - (step1FlowAt φ u (g (k - 1), g k)) := by
    filter_upwards [hle'] with φ hφ
    exact sub_nonneg.2 hφ
  have hint := (s19_integrable_flowValue (κ ω) v g' k').sub (s19_integrable_flowValue (κ ω) u g k)
  have hz : ∫ φ, ((step1FlowAt φ v (g' (k' - 1), g' k')) - (step1FlowAt φ u (g (k - 1), g k))) ∂(κ ω) = 0 := by
    rw [integral_sub (s19_integrable_flowValue (κ ω) v g' k') (s19_integrable_flowValue (κ ω) u g k),
      hmean hk' hg' hJ', hmean hk hg hJ, sub_self]
  have := (integral_eq_zero_iff_of_nonneg_ae h0 hint).1 hz
  filter_upwards [this] with φ hφ
  have : (step1FlowAt φ v (g' (k' - 1), g' k')) - (step1FlowAt φ u (g (k - 1), g k)) = 0 := hφ
  linarith

/-- Pairwise collapse at a fixed configuration, for two arbitrary good rays. -/
private theorem s19_pair {κ : Kernel Config FlowSpace} [IsMarkovKernel κ]
    {Gm Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config} {α : ℝ} (hω : IsMetricConfig ω)
    (hGmr : ∀ x, Gm ω x ∈ rays ω x)
    (hgood : ∀ᵐ φ ∂(κ ω), StabGood Gm (ω, φ))
    (hα : ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k → IsGoodRay (Gm ω u) ω u k g →
      EndsCCW (Ga ω u) g (Gb ω u) → phiMeanVersion κ ω u g = α)
    {u v : ℤ × ℤ} {k k' : ℕ} {g g' : ℕ → ℤ × ℤ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hg : IsGoodRay (Gm ω u) ω u k g) (hg' : IsGoodRay (Gm ω v) ω v k' g')
    (hJ : EndsCCW (Ga ω u) g (Gb ω u)) (hJ' : EndsCCW (Ga ω v) g' (Gb ω v)) :
    ∀ᵐ φ ∂(κ ω), (step1FlowAt φ u (g (k - 1), g k)) = (step1FlowAt φ v (g' (k' - 1), g' k')) := by
  have hE : Gm ω 0 ∈ rays ω (Gm ω 0 0) := by
    have h0 := hGmr 0
    rw [h0.1]; exact h0
  have hgr : g ∈ rays ω (g 0) := by rw [hg.1.1]; exact hg.1
  have hgr' : g' ∈ rays ω (g' 0) := by rw [hg'.1.1]; exact hg'.1
  rcases endsLE_or_endsLT hω hE hgr hgr' with h | h
  · exact s19_core hgood hα hk hk' hg hg' hJ hJ' h
  · filter_upwards [s19_core hgood hα hk' hk hg' hg hJ' hJ (s19_endsLE_of_endsLT h)] with φ hφ
    exact hφ.symm

private theorem s19_coord {α : Type*} [MeasurableSpace α] {G : α → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : Measurable G) (x : ℤ × ℤ) (k : ℕ) : Measurable fun a => G a x k :=
  (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hG)

private theorem s19_ray {α : Type*} [MeasurableSpace α] {f : α → ℕ → ℤ × ℤ}
    (hf : ∀ k, Measurable fun a => f a k) : Measurable f :=
  measurable_pi_iff.2 hf

theorem ae_flowValue_eq_of_phiMeanVersion_eq (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ}
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (hgm : ∀ v Q k, Measurable fun ω => gmax v Q ω k)
    (hgmax : ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω))
    (ν : ProbabilityMeasure (Config × FlowSpace)) (κ : Kernel Config FlowSpace) [IsMarkovKernel κ]
    (hκν : (ν : Measure (Config × FlowSpace)) = P.compProd κ)
    (hκgood : ∀ᵐ ω ∂P, ∀ᵐ φ ∂(κ ω), StabGood Gm (ω, φ)) (α : ℝ)
    (hα : ∀ᵐ ω ∂P, ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k → IsGoodRay (Gm ω u) ω u k g →
      EndsCCW (Ga ω u) g (Gb ω u) → phiMeanVersion κ ω u g = α) :
    ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u v : ℤ × ℤ) (k k' : ℕ) (g g' : ℕ → ℤ × ℤ),
      1 ≤ k → 1 ≤ k' → IsGoodRay (Gm p.1 u) p.1 u k g → EndsCCW (Ga p.1 u) g (Gb p.1 u) →
      IsGoodRay (Gm p.1 v) p.1 v k' g' → EndsCCW (Ga p.1 v) g' (Gb p.1 v) →
      (step1FlowAt p.2 u (g (k - 1), g k)) = (step1FlowAt p.2 v (g' (k' - 1), g' k')) := by
  have hGam := s19_coord hGa.1.1
  have hGbm := s19_coord hGb.1.1
  have hGmm := s19_coord hGm.1.1
  have hr := hGm.1.2.1
  let ι := (ℤ × ℤ) × List (ℤ × ℤ) × (ℤ × ℤ) × List (ℤ × ℤ)
  let C : ι → Set Config := fun i =>
    {ω | (1 ≤ i.2.1.length ∧ (cyl ω i.1 i.2.1).Nonempty ∧
        i.2.1 ≠ pathPrefix (Gm ω i.1) i.2.1.length) ∧
      EndsCCW (Ga ω i.1) (gmax i.1 i.2.1 ω) (Gb ω i.1) ∧
      (1 ≤ i.2.2.2.length ∧ (cyl ω i.2.2.1 i.2.2.2).Nonempty ∧
        i.2.2.2 ≠ pathPrefix (Gm ω i.2.2.1) i.2.2.2.length) ∧
      EndsCCW (Ga ω i.2.2.1) (gmax i.2.2.1 i.2.2.2 ω) (Gb ω i.2.2.1)}
  have hC : ∀ i, MeasurableSet (C i) := by
    intro i
    refine (measurableSet_code Gm hGmm i.1 i.2.1).inter
      ((PartA.measurableSet_endsCCW (s19_ray (hGam i.1)) (s19_ray (hgm i.1 i.2.1))
        (s19_ray (hGbm i.1))).inter
      ((measurableSet_code Gm hGmm i.2.2.1 i.2.2.2).inter
      (PartA.measurableSet_endsCCW (s19_ray (hGam i.2.2.1)) (s19_ray (hgm i.2.2.1 i.2.2.2))
        (s19_ray (hGbm i.2.2.1)))))
  let A : ι → Set (Config × FlowSpace) := fun i =>
    {p | p.1 ∈ C i → (step1FlowAt p.2 i.1 ((gmax i.1 i.2.1 p.1) (i.2.1.length - 1), (gmax i.1 i.2.1 p.1) i.2.1.length)) =
      (step1FlowAt p.2 i.2.2.1 ((gmax i.2.2.1 i.2.2.2 p.1) (i.2.2.2.length - 1), (gmax i.2.2.1 i.2.2.2 p.1) i.2.2.2.length))}
  have hA : ∀ i, MeasurableSet (A i) := by
    intro i
    have h1 : MeasurableSet {p : Config × FlowSpace | (step1FlowAt p.2 i.1 ((gmax i.1 i.2.1 p.1) (i.2.1.length - 1), (gmax i.1 i.2.1 p.1) i.2.1.length)) = (step1FlowAt p.2 i.2.2.1 ((gmax i.2.2.1 i.2.2.2 p.1) (i.2.2.2.length - 1), (gmax i.2.2.1 i.2.2.2 p.1) i.2.2.2.length))} :=
      measurableSet_eq_fun (measurable_edgeValue_comp (hgm i.1 i.2.1) i.1 _)
        (measurable_edgeValue_comp (hgm i.2.2.1 i.2.2.2) i.2.2.1 _)
    have : A i = ((fun p : Config × FlowSpace => p.1) ⁻¹' C i)ᶜ ∪ {p : Config × FlowSpace |
        (step1FlowAt p.2 i.1 ((gmax i.1 i.2.1 p.1) (i.2.1.length - 1), (gmax i.1 i.2.1 p.1) i.2.1.length)) =
          (step1FlowAt p.2 i.2.2.1 ((gmax i.2.2.1 i.2.2.2 p.1) (i.2.2.2.length - 1), (gmax i.2.2.1 i.2.2.2 p.1) i.2.2.2.length))} := by
      ext p
      simp only [A, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
    rw [this]
    exact ((hC i).preimage measurable_fst).compl.union h1
  have hall : ∀ i, ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), p ∈ A i := by
    intro i
    rw [hκν]
    refine (Measure.ae_compProd_iff (μ := P) (κ := κ) (hA i)).2 ?_
    filter_upwards [ae_isMetricConfig P hP, hr, hgmax, hα, hκgood] with ω hω hrω hgmω hαω hgdω
    by_cases hc : ω ∈ C i
    · obtain ⟨⟨c1, c2, c3⟩, J1, ⟨d1, d2, d3⟩, J2⟩ := hc
      obtain ⟨m1, m2⟩ := hgmω _ _ c2 c3
      obtain ⟨n1, n2⟩ := hgmω _ _ d2 d3
      filter_upwards [s19_pair hω hrω hgdω hαω c1 d1 (isGoodRay_of_isMax c3 m1 m2)
        (isGoodRay_of_isMax d3 n1 n2) J1 J2] with φ hφ
      exact fun _ => hφ
    · exact Eventually.of_forall fun φ h => absurd h hc
  have hae : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ i, p ∈ A i := ae_all_iff.2 hall
  have hfst : ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), IsMetricConfig p.1 ∧
      ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl p.1 v Q).Nonempty →
        Q ≠ pathPrefix (Gm p.1 v) Q.length →
        gmax v Q p.1 ∈ cyl p.1 v Q ∧ ∀ g ∈ cyl p.1 v Q, EndsLE (Gm p.1 v) g (gmax v Q p.1) := by
    rw [hκν]
    have h0 : ∀ᵐ ω ∂((P.compProd κ).map Prod.fst), IsMetricConfig ω ∧
        ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
          Q ≠ pathPrefix (Gm ω v) Q.length →
          gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω) := by
      have h1 : (P.compProd κ).map Prod.fst = P := Measure.fst_compProd P κ
      rw [h1]
      filter_upwards [ae_isMetricConfig P hP, hgmax] with ω h1 h2 using ⟨h1, h2⟩
    exact ae_of_ae_map measurable_fst.aemeasurable h0
  filter_upwards [hae, hfst] with p hp ⟨hω, hgmp⟩
  intro u v k k' g g' hk hk' hg J hg' J'
  have e1 : gmax u (pathPrefix g k) p.1 = g := by
    have hne : pathPrefix g k ≠ pathPrefix (Gm p.1 u) (pathPrefix g k).length := by
      rw [length_pathPrefix]; exact hg.2.1
    obtain ⟨m1, m2⟩ := hgmp u _ ⟨g, mem_cyl_pathPrefix hg.1 k⟩ hne
    exact eq_of_isGoodRay_of_isMax hω hg m1 m2
  have e2 : gmax v (pathPrefix g' k') p.1 = g' := by
    have hne : pathPrefix g' k' ≠ pathPrefix (Gm p.1 v) (pathPrefix g' k').length := by
      rw [length_pathPrefix]; exact hg'.2.1
    obtain ⟨m1, m2⟩ := hgmp v _ ⟨g', mem_cyl_pathPrefix hg'.1 k'⟩ hne
    exact eq_of_isGoodRay_of_isMax hω hg' m1 m2
  have hmem : p.1 ∈ C (u, pathPrefix g k, v, pathPrefix g' k') := by
    refine ⟨⟨?_, ⟨g, mem_cyl_pathPrefix hg.1 k⟩, ?_⟩, ?_, ⟨?_, ⟨g', mem_cyl_pathPrefix hg'.1 k'⟩, ?_⟩, ?_⟩
    · simpa using hk
    · rw [length_pathPrefix]; exact hg.2.1
    · show EndsCCW _ (gmax u (pathPrefix g k) p.1) _
      rw [e1]; exact J
    · simpa using hk'
    · rw [length_pathPrefix]; exact hg'.2.1
    · show EndsCCW _ (gmax v (pathPrefix g' k') p.1) _
      rw [e2]; exact J'
  have key := hp (u, pathPrefix g k, v, pathPrefix g' k') hmem
  simpa [e1, e2, length_pathPrefix] using key

end AhlbergHoffman.A2.PartD
