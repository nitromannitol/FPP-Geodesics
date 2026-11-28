/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Infra.FlowValue

public import AhlbergHoffman.A2.PartD.Route.Psi.Step1.Basic

/-!
# Stabilization and cross-root order under the limit law
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal unitInterval

namespace AhlbergHoffman.A2.PartD

variable {Ωs : Set Config}

open Classical

/-- Almost surely under the limit law, the first coordinate lies in a full measurable set. -/
theorem step1_ae_fst_mem (P : Measure Config) [IsProbabilityMeasure P]
    {νs : ℕ → ProbabilityMeasure (Config × FlowSpace)}
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (hmarg : ∀ m, (νs m : Measure (Config × FlowSpace)).map Prod.fst = P) {G : Set Config}
    (hG : MeasurableSet G) (hG0 : P Gᶜ = 0) :
    ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), p.1 ∈ G := by
  have hξ : Measurable fun ω : Config => if ω ∈ G then true else false :=
    Measurable.ite hG measurable_const measurable_const
  have hF : IsClosed {q : Bool × FlowSpace | q.1 = true} :=
    (isClosed_discrete ({true} : Set Bool)).preimage continuous_fst
  have hP1 : P G = 1 := (prob_compl_eq_zero_iff hG).1 hG0
  have key := ae_mem_of_tendsto_measure_closed (Z := Bool) P hν hmarg hξ hF (by
    have : ∀ m, (νs m : Measure (Config × FlowSpace))
        {p | ((if p.1 ∈ G then true else false), p.2) ∈ {q : Bool × FlowSpace | q.1 = true}} = 1 := by
      intro m
      have : {p : Config × FlowSpace | ((if p.1 ∈ G then true else false), p.2) ∈
          {q : Bool × FlowSpace | q.1 = true}} = Prod.fst ⁻¹' G := by
        ext p; simp
      rw [this, ← Measure.map_apply measurable_fst hG, hmarg m, hP1]
    simp only [this]
    exact tendsto_const_nhds)
  filter_upwards [key] with p hp
  simpa using hp

theorem ae_flowLimit_stabilization_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (hgm : ∀ v Q k, Measurable fun ω => gmax v Q ω k)
    (hgmax : ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν)) :
    ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (n : ℕ),
      1 ≤ Q.length → Q.length ≤ n → (cyl p.1 v Q).Nonempty → Q ≠ pathPrefix (Gm p.1 v) Q.length →
        ∀ e e' : DirEdge, e.1 = (gmax v Q p.1 (n - 1), gmax v Q p.1 n) →
          e'.1 = (gmax v Q p.1 (Q.length - 1), gmax v Q p.1 Q.length) → (p.2 v e : ℝ) = p.2 v e' := by
  obtain ⟨hprob, hmarg0, -, -⟩ := flowLaw_stationary_tight_proof P hP M hM hGm hΩs
    (aemeasurable_flowN_proof P hP M hM hGm hΩs)
  have hmarg : ∀ m, (νs m : Measure (Config × FlowSpace)).map Prod.fst = P := fun m => by
    rw [(hνs m).choose_spec]; exact hmarg0 _
  obtain ⟨G, hGmeas, hG0, hGgood⟩ := step1_exists_good P hP hGm hΩs gmax hgmax
  have hGae := step1_ae_fst_mem P ν hν hmarg hGmeas hG0
  have hcoord : ∀ x k, Measurable fun ω => Gm ω x k := measurable_coord_of_canonical hGm.1.1
  have key : ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (n : ℕ),
      ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), p.1 ∈ G → 1 ≤ Q.length → Q.length ≤ n →
        (cyl p.1 v Q).Nonempty → Q ≠ pathPrefix (Gm p.1 v) Q.length →
        (step1FlowAt p.2 v ((gmax v Q p.1) (n - 1), (gmax v Q p.1) n)) = (step1FlowAt p.2 v ((gmax v Q p.1) (Q.length - 1), (gmax v Q p.1) Q.length)) := by
    intro v Q n
    set k := Q.length with hk
    set A : Set Config := G ∩ {ω | 1 ≤ Q.length ∧ (cyl ω v Q).Nonempty ∧
      Q ≠ pathPrefix (Gm ω v) Q.length} with hA
    have hAm : MeasurableSet A := hGmeas.inter (measurableSet_code Gm hcoord v Q)
    set ξ : Config → Step1Z := fun ω =>
      ((if ω ∈ A then true else false), (gmax v Q ω (k - 1), gmax v Q ω k), (gmax v Q ω (n - 1), gmax v Q ω n))
      with hξdef
    have hξ : Measurable ξ :=
      (Measurable.ite hAm measurable_const measurable_const).prodMk
        ((((hgm v Q (k - 1)).prodMk (hgm v Q k))).prodMk ((hgm v Q (n - 1)).prodMk (hgm v Q n)))
    have hSm : MeasurableSet {p : Config × FlowSpace | (ξ p.1, p.2) ∈ step1Fstab v} :=
      (hξ.comp measurable_fst |>.prodMk measurable_snd) (isClosed_step1Fstab v).measurableSet
    by_cases hkn : k ≤ n
    · have hlim : ∀ m, (νs m : Measure (Config × FlowSpace))
          {p | (ξ p.1, p.2) ∈ step1Fstab v} = 1 := by
        intro m
        rw [(hνs m).choose_spec]
        have := hprob (L m)
        have hle := step1_flowLaw_compl_le (Ωs := Ωs) P M Gm (L m) (aemeasurable_flowN_proof P hP M hM hGm hΩs _)
          hSm hG0 (B := ∅) (by
            intro ω hω U _
            show (ξ ω, flowN M Gm Ωs (L m) ω U) ∈ step1Fstab v
            by_cases hA' : ω ∈ A
            · obtain ⟨hωG, h1, hne, hpre⟩ := hA'
              obtain ⟨⟨hmet, hrays, hco, hmax⟩, hωs⟩ := hGgood ω hωG
              obtain ⟨hmem, hle'⟩ := hmax v Q hne hpre
              have hgood := isGoodRay_of_isMax hpre hmem hle'
              have e1 := step1_flowValue_eq_cellMass M Gm hmet hωs
                (hco 0 v) hgood h1 (L m) U (le_refl _)
              have e2 := step1_flowValue_eq_cellMass M Gm hmet hωs
                (hco 0 v) hgood h1 (L m) U hkn
              right
              have e3 := (e1.trans e2.symm).symm
              rw [flowValue_eq_step1FlowAt, flowValue_eq_step1FlowAt] at e3
              exact e3.symm
            · left
              simp [ξ, hA'])
        simp only [measure_empty] at hle
        exact le_antisymm prob_le_one (by simpa using step1_one_sub_le _ hSm hle)
      have := ae_mem_of_tendsto_measure_closed (Z := Step1Z) P hν hmarg hξ (isClosed_step1Fstab v)
        (by simp only [hlim]; exact tendsto_const_nhds)
      filter_upwards [this] with p hp hpG h1 h2 hne hpre
      have hpA : p.1 ∈ A := ⟨hpG, h1, hne, hpre⟩
      rcases hp with hp | hp
      · simp [ξ, hpA] at hp
      · exact hp.symm
    · filter_upwards with p hpG h1 h2 using absurd h2 hkn
  filter_upwards [hGae, ae_all_iff.2 fun v : ℤ × ℤ => ae_all_iff.2 fun Q : List (ℤ × ℤ) =>
    ae_all_iff.2 fun n : ℕ => key v Q n] with p hpG hp v Q n
  intro h1 h2 hne hpre e e' he he'
  have h := hp v Q n hpG h1 h2 hne hpre
  rw [← he, ← he', step1FlowAt_eq_of_edge, step1FlowAt_eq_of_edge] at h
  exact h

end AhlbergHoffman.A2.PartD
