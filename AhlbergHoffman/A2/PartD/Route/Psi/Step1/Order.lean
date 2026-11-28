/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Infra.FlowValue

public import AhlbergHoffman.A2.PartD.Route.Psi.Step1.Main

/-!
# Cross-root monotonicity under the limit law
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal unitInterval

namespace AhlbergHoffman.A2.PartD

variable {Ωs : Set Config}

open Classical

theorem step1_tendsto_offset_bound (C : ℝ≥0∞) (hC : C ≠ ⊤) (L : ℕ → ℕ)
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun m => C / (2 * (L m : ℝ≥0∞) + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m => ((2 * L m + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_nat_nhds_top.comp
      (tendsto_atTop_mono (fun m => by omega) hL)
  have h2 : Tendsto (fun m => (((2 * L m + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) := by
    have := ((continuous_inv (G := ℝ≥0∞)).tendsto ⊤).comp h1
    rw [ENNReal.inv_top] at this
    refine this.congr fun m => ?_
    simp
  have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr hC)
  simp only [mul_zero] at h3
  refine h3.congr fun m => ?_
  push_cast
  rw [div_eq_mul_inv]

theorem ae_flowLimit_order_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (hgm : ∀ v Q k, Measurable fun ω => gmax v Q ω k)
    (hgmax : ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν)) :
    ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), ∀ (u v : ℤ × ℤ) (Q Q' : List (ℤ × ℤ)),
      1 ≤ Q.length → 1 ≤ Q'.length → (cyl p.1 u Q).Nonempty → (cyl p.1 v Q').Nonempty →
        Q ≠ pathPrefix (Gm p.1 u) Q.length → Q' ≠ pathPrefix (Gm p.1 v) Q'.length →
        EndsLE (Gm p.1 0) (gmax u Q p.1) (gmax v Q' p.1) →
          ∀ e e' : DirEdge, e.1 = (gmax u Q p.1 (Q.length - 1), gmax u Q p.1 Q.length) →
            e'.1 = (gmax v Q' p.1 (Q'.length - 1), gmax v Q' p.1 Q'.length) → (p.2 u e : ℝ) ≤ p.2 v e' := by
  obtain ⟨hprob, hmarg0, -, -⟩ := flowLaw_stationary_tight_proof P hP M hM hGm hΩs
    (aemeasurable_flowN_proof P hP M hM hGm hΩs)
  have hmarg : ∀ m, (νs m : Measure (Config × FlowSpace)).map Prod.fst = P := fun m => by
    rw [(hνs m).choose_spec]; exact hmarg0 _
  obtain ⟨G, hGmeas, hG0, hGgood⟩ := step1_exists_good P hP hGm hΩs gmax hgmax
  have hGae := step1_ae_fst_mem P ν hν hmarg hGmeas hG0
  have hcoord : ∀ x k, Measurable fun ω => Gm ω x k := measurable_coord_of_canonical hGm.1.1
  have hGm0 : Measurable fun ω => Gm ω 0 := (measurable_pi_apply 0).comp hGm.1.1
  have hgmm : ∀ v Q, Measurable fun ω => gmax v Q ω := fun v Q => measurable_pi_iff.2 (hgm v Q)
  have key : ∀ (u v : ℤ × ℤ) (Q Q' : List (ℤ × ℤ)),
      ∀ᵐ p ∂(ν : Measure (Config × FlowSpace)), p.1 ∈ G →
      1 ≤ Q.length → 1 ≤ Q'.length → (cyl p.1 u Q).Nonempty → (cyl p.1 v Q').Nonempty →
        Q ≠ pathPrefix (Gm p.1 u) Q.length → Q' ≠ pathPrefix (Gm p.1 v) Q'.length →
        EndsLE (Gm p.1 0) (gmax u Q p.1) (gmax v Q' p.1) →
          (step1FlowAt p.2 u ((gmax u Q p.1) (Q.length - 1), (gmax u Q p.1) Q.length)) ≤ (step1FlowAt p.2 v ((gmax v Q' p.1) (Q'.length - 1), (gmax v Q' p.1) Q'.length)) := by
    intro u v Q Q'
    set k := Q.length with hk
    set k' := Q'.length with hk'
    set A : Set Config := G ∩ ({ω | 1 ≤ Q.length ∧ (cyl ω u Q).Nonempty ∧
        Q ≠ pathPrefix (Gm ω u) Q.length} ∩ ({ω | 1 ≤ Q'.length ∧ (cyl ω v Q').Nonempty ∧
        Q' ≠ pathPrefix (Gm ω v) Q'.length} ∩
        {ω | EndsLE (Gm ω 0) (gmax u Q ω) (gmax v Q' ω)})) with hA
    have hAm : MeasurableSet A :=
      hGmeas.inter ((measurableSet_code Gm hcoord u Q).inter
        ((measurableSet_code Gm hcoord v Q').inter
          (measurableSet_endsLE_comp hGm0 (hgmm u Q) (hgmm v Q'))))
    set ξ : Config → Step1Z := fun ω =>
      ((if ω ∈ A then true else false), (gmax u Q ω (k - 1), gmax u Q ω k),
        (gmax v Q' ω (k' - 1), gmax v Q' ω k')) with hξdef
    have hξ : Measurable ξ :=
      (Measurable.ite hAm measurable_const measurable_const).prodMk
        (((hgm u Q (k - 1)).prodMk (hgm u Q k)).prodMk ((hgm v Q' (k' - 1)).prodMk (hgm v Q' k')))
    have hSm : MeasurableSet {p : Config × FlowSpace | (ξ p.1, p.2) ∈ step1Ford u v} :=
      (hξ.comp measurable_fst |>.prodMk measurable_snd) (isClosed_step1Ford u v).measurableSet
    set C : ℝ≥0∞ := ((|u.1 - v.1| + |u.2 - v.2|).toNat : ℝ≥0∞) with hC
    have hbound : ∀ m, 1 - C / (2 * (L m : ℝ≥0∞) + 1) ≤
        (νs m : Measure (Config × FlowSpace)) {p | (ξ p.1, p.2) ∈ step1Ford u v} := by
      intro m
      rw [(hνs m).choose_spec]
      have := hprob (L m)
      have hle := step1_flowLaw_compl_le (Ωs := Ωs) P M Gm (L m) (aemeasurable_flowN_proof P hP M hM hGm hΩs _)
        hSm hG0 (B := {U | cellBlock (L m) U u ≠ cellBlock (L m) U v}) (by
          intro ω hω U hU
          have hU' : cellBlock (L m) U u = cellBlock (L m) U v := not_not.1 hU
          show (ξ ω, flowN M Gm Ωs (L m) ω U) ∈ step1Ford u v
          by_cases hA' : ω ∈ A
          · obtain ⟨hωG, ⟨h1, hne, hpre⟩, ⟨h1', hne', hpre'⟩, hle⟩ := hA'
            obtain ⟨⟨hmet, hrays, hco, hmax⟩, hωs⟩ := hGgood ω hωG
            obtain ⟨hmem, hle1⟩ := hmax u Q hne hpre
            obtain ⟨hmem', hle2⟩ := hmax v Q' hne' hpre'
            have hgood := isGoodRay_of_isMax hpre hmem hle1
            have hgood' := isGoodRay_of_isMax hpre' hmem' hle2
            have e1 := step1_flowValue_eq_cellMass M Gm hmet hωs
              (hco 0 u) hgood h1 (L m) U (le_refl _)
            have e2 := step1_flowValue_eq_cellMass M Gm hmet hωs
              (hco 0 v) hgood' h1' (L m) U (le_refl _)
            have e3 : (step1FlowAt (flowN M Gm Ωs (L m) ω U) u ((gmax u Q ω) (k - 1), (gmax u Q ω) k)) ≤
                (step1FlowAt (flowN M Gm Ωs (L m) ω U) v ((gmax v Q' ω) (k' - 1), (gmax v Q' ω) k')) := by
              rw [e1, e2, cellMass_eq_of_cellBlock_eq M (Gm ω 0) (L m) ω hU']
              exact cellMass_mono M (Gm ω 0) (L m) ω U v hle
            right
            rw [flowValue_eq_step1FlowAt, flowValue_eq_step1FlowAt] at e3
            exact e3
          · left
            simp [ξ, hA'])
      have hle' : flowLaw P M Gm Ωs (L m) (aemeasurable_flowN_proof P hP M hM hGm hΩs _) {p | (ξ p.1, p.2) ∈ step1Ford u v}ᶜ ≤
          C / (2 * (L m : ℝ≥0∞) + 1) :=
        hle.trans ((cellBlock_facts_proof (L m)).2.2 u v)
      exact step1_one_sub_le _ hSm hle'
    have hlim : Tendsto (fun m => (νs m : Measure (Config × FlowSpace))
        {p | (ξ p.1, p.2) ∈ step1Ford u v}) atTop (𝓝 1) := by
      have hb := step1_tendsto_offset_bound C (by simp [hC]) L hL
      have hlow : Tendsto (fun m => 1 - C / (2 * (L m : ℝ≥0∞) + 1)) atTop (𝓝 1) := by
        have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hb (Or.inl ENNReal.one_ne_top)
        simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hbound
        (fun m => prob_le_one)
    have := ae_mem_of_tendsto_measure_closed (Z := Step1Z) P hν hmarg hξ (isClosed_step1Ford u v)
      hlim
    filter_upwards [this] with p hp hpG h1 h1' hne hne' hpre hpre' hle
    have hpA : p.1 ∈ A := ⟨hpG, ⟨h1, hne, hpre⟩, ⟨h1', hne', hpre'⟩, hle⟩
    rcases hp with hp | hp
    · simp [ξ, hpA] at hp
    · exact hp
  filter_upwards [hGae, ae_all_iff.2 fun u : ℤ × ℤ => ae_all_iff.2 fun v : ℤ × ℤ =>
    ae_all_iff.2 fun Q : List (ℤ × ℤ) => ae_all_iff.2 fun Q' : List (ℤ × ℤ) => key u v Q Q']
    with p hpG hp u v Q Q'
  intro h1 h1' hne hne' hpre hpre' hle e e' he he'
  have h := hp u v Q Q' hpG h1 h1' hne hne' hpre hpre' hle
  rw [← he, ← he', step1FlowAt_eq_of_edge, step1FlowAt_eq_of_edge] at h
  exact h

end AhlbergHoffman.A2.PartD
