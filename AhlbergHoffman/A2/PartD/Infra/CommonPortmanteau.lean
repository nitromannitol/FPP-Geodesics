/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Portmanteau for a common-marginal pushforward (`lem:common-portmanteau`)

Weak convergence of probability measures on `Ω × Y` with marginals converging setwise on `Ω`,
transported by `p ↦ (ξ p.1, p.2)` for a Lusin-continuous `ξ`: closed/open Portmanteau inequalities
and convergence of integrals of bounded continuous functions.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace AhlbergHoffman.A2.PartD

private theorem cpm_continuousOn {Ω Y Z : Type*} [TopologicalSpace Ω] [TopologicalSpace Y]
    [TopologicalSpace Z] {ξ : Ω → Z} {K : Set Ω} (hK : ContinuousOn ξ K) :
    ContinuousOn (fun p : Ω × Y => (ξ p.1, p.2)) (Prod.fst ⁻¹' K) :=
  ((hK.comp continuousOn_fst (fun _ h => h)).prodMk continuousOn_snd)

private theorem cpm_marg_tendsto {Ω Y : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {ν : ℕ → ProbabilityMeasure (Ω × Y)}
    (hmarg : ∀ B : Set Ω, MeasurableSet B →
      Tendsto (fun m => (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' B)) atTop (𝓝 (P B)))
    {K : Set Ω} (hK : IsClosed K) :
    Tendsto (fun m => (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' Kᶜ)) atTop (𝓝 (P Kᶜ)) :=
  hmarg _ hK.measurableSet.compl

theorem commonMarginal_limsup_measure_le
    {Ω Y Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] {ν : ℕ → ProbabilityMeasure (Ω × Y)}
    {ν₀ : ProbabilityMeasure (Ω × Y)} (hν : Tendsto ν atTop (𝓝 ν₀))
    (hmarg : ∀ B : Set Ω, MeasurableSet B →
      Tendsto (fun m => (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' B)) atTop (𝓝 (P B)))
    {ξ : Ω → Z}
    (hξ : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Ω, IsClosed K ∧ P Kᶜ < ε ∧ ContinuousOn ξ K)
    {F : Set (Z × Y)} (hF : IsClosed F) :
    atTop.limsup (fun m => (ν m : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ F}) ≤
      (ν₀ : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ F} := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨K, hKc, hPK, hKξ⟩ := hξ (ε : ℝ≥0∞) (by exact_mod_cast hε)
  set g : Ω × Y → Z × Y := fun p => (ξ p.1, p.2) with hg
  have hcl : IsClosed (Prod.fst ⁻¹' K ∩ g ⁻¹' F) :=
    (cpm_continuousOn (Y := Y) hKξ).preimage_isClosed_of_isClosed (hKc.preimage continuous_fst) hF
  have hsub : {p | g p ∈ F} ⊆ (Prod.fst ⁻¹' K ∩ g ⁻¹' F) ∪ Prod.fst ⁻¹' Kᶜ := by
    intro p hp
    by_cases h : p.1 ∈ K
    · exact Or.inl ⟨h, hp⟩
    · exact Or.inr h
  have hlim := cpm_marg_tendsto hmarg hKc
  have h3 : ∀ᶠ m in atTop, (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' Kᶜ) ≤ ε :=
    (hlim.eventually (gt_mem_nhds hPK)).mono fun _ h => h.le
  calc atTop.limsup (fun m => (ν m : Measure (Ω × Y)) {p | g p ∈ F})
      ≤ atTop.limsup (fun m => (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' K ∩ g ⁻¹' F) + ε) := by
        refine limsup_le_limsup (h3.mono fun m hm => ?_)
        exact ((measure_mono (μ := (ν m : Measure (Ω × Y))) hsub).trans (measure_union_le _ _)).trans (by gcongr)
    _ = atTop.limsup (fun m => (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' K ∩ g ⁻¹' F)) + ε :=
        limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ (ν₀ : Measure (Ω × Y)) (Prod.fst ⁻¹' K ∩ g ⁻¹' F) + ε := by
        gcongr
        exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν hcl
    _ ≤ (ν₀ : Measure (Ω × Y)) {p | g p ∈ F} + ε := by
        gcongr
        exact inter_subset_right

theorem commonMarginal_le_liminf_measure
    {Ω Y Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] {ν : ℕ → ProbabilityMeasure (Ω × Y)}
    {ν₀ : ProbabilityMeasure (Ω × Y)} (hν : Tendsto ν atTop (𝓝 ν₀))
    (hmarg : ∀ B : Set Ω, MeasurableSet B →
      Tendsto (fun m => (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' B)) atTop (𝓝 (P B)))
    {ξ : Ω → Z}
    (hξ : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Ω, IsClosed K ∧ P Kᶜ < ε ∧ ContinuousOn ξ K)
    {O : Set (Z × Y)} (hO : IsOpen O) :
    (ν₀ : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ O} ≤
      atTop.liminf (fun m => (ν m : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ O}) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ≥0∞) + δ = (ε : ℝ≥0∞) :=
    ⟨ε / 2, by positivity, by rw [← ENNReal.coe_add, add_halves]⟩
  obtain ⟨K, hKc, hPK, hKξ⟩ := hξ (δ : ℝ≥0∞) (by exact_mod_cast hδ)
  set g : Ω × Y → Z × Y := fun p => (ξ p.1, p.2) with hg
  obtain ⟨W, hW, hWeq⟩ := continuousOn_iff'.1 (cpm_continuousOn (Y := Y) hKξ) O hO
  have hU : IsOpen (Prod.fst ⁻¹' Kᶜ : Set (Ω × Y)) := hKc.isOpen_compl.preimage continuous_fst
  have hlim := cpm_marg_tendsto hmarg hKc
  -- upper bound for the limit measure
  have hν0 : (ν₀ : Measure (Ω × Y)) (Prod.fst ⁻¹' Kᶜ) ≤ P Kᶜ := by
    have := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hU
    rwa [hlim.liminf_eq] at this
  have hA : {p | g p ∈ O} ⊆ W ∪ Prod.fst ⁻¹' Kᶜ := by
    intro p hp
    by_cases h : p.1 ∈ K
    · have : p ∈ g ⁻¹' O ∩ Prod.fst ⁻¹' K := ⟨hp, h⟩
      rw [hWeq] at this
      exact Or.inl this.1
    · exact Or.inr h
  have hB : W ⊆ {p | g p ∈ O} ∪ Prod.fst ⁻¹' Kᶜ := by
    intro p hp
    by_cases h : p.1 ∈ K
    · have : p ∈ W ∩ Prod.fst ⁻¹' K := ⟨hp, h⟩
      rw [← hWeq] at this
      exact Or.inl this.1
    · exact Or.inr h
  have h1 : (ν₀ : Measure (Ω × Y)) {p | g p ∈ O} ≤
      (ν₀ : Measure (Ω × Y)) W + δ := by
    calc _ ≤ (ν₀ : Measure (Ω × Y)) W + (ν₀ : Measure (Ω × Y)) (Prod.fst ⁻¹' Kᶜ) :=
          (measure_mono hA).trans (measure_union_le _ _)
      _ ≤ _ := by gcongr; exact hν0.trans hPK.le
  have h2 : (ν₀ : Measure (Ω × Y)) W ≤
      atTop.liminf (fun m => (ν m : Measure (Ω × Y)) {p | g p ∈ O}) + δ := by
    have h3 : ∀ᶠ m in atTop, (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' Kᶜ) ≤ δ :=
      (hlim.eventually (gt_mem_nhds hPK)).mono fun _ h => h.le
    calc (ν₀ : Measure (Ω × Y)) W
        ≤ atTop.liminf (fun m => (ν m : Measure (Ω × Y)) W) :=
          ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hW
      _ ≤ atTop.liminf (fun m => (ν m : Measure (Ω × Y)) {p | g p ∈ O} + δ) := by
          refine liminf_le_liminf (h3.mono fun m hm => ?_)
          exact ((measure_mono hB).trans (measure_union_le _ _)).trans (by gcongr)
      _ = _ := liminf_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)
  calc (ν₀ : Measure (Ω × Y)) {p | g p ∈ O} ≤ _ := h1
    _ ≤ (atTop.liminf (fun m => (ν m : Measure (Ω × Y)) {p | g p ∈ O}) + δ) + δ :=
        add_le_add h2 le_rfl
    _ = _ := by rw [add_assoc, hδε]

private theorem cpm_integral_diff_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) {C : ℝ}
    (hfb : ∀ x, ‖f x‖ ≤ C) (hgb : ∀ x, ‖g x‖ ≤ C) {S : Set α} (hS : MeasurableSet S)
    (heq : ∀ x ∈ S, f x = g x) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ 2 * C * μ.real Sᶜ := by
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hfb)
  have hgi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hgb)
  have hb : Integrable (Sᶜ.indicator fun _ => 2 * C) μ := (integrable_const _).indicator hS.compl
  have key := norm_integral_le_of_norm_le (f := fun x => f x - g x) hb
    (Eventually.of_forall fun x => by
      by_cases hx : x ∈ S
      · simp [heq x hx, hx]
      · have h1 := hfb x
        have h2 := hgb x
        rw [Real.norm_eq_abs] at h1 h2
        simp only [indicator_of_mem (show x ∈ Sᶜ from hx), Real.norm_eq_abs]
        calc |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
          _ ≤ 2 * C := by linarith)
  rw [integral_sub hfi hgi, integral_indicator_const _ hS.compl, smul_eq_mul] at key
  rw [Real.norm_eq_abs] at key
  linarith

private theorem cpm_delta_exists (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ 2 * C * (δ : ℝ) ≤ η / 4 := by
  refine ⟨(η / (8 * (C + 1))).toNNReal, ?_, ?_⟩
  · exact Real.toNNReal_pos.2 (by positivity)
  · rw [Real.coe_toNNReal _ (by positivity)]
    calc 2 * C * (η / (8 * (C + 1))) = η / 4 * (C / (C + 1)) := by field_simp; ring
      _ ≤ η / 4 * 1 := by
        gcongr
        exact (div_le_one (by linarith)).2 (by linarith)
      _ = η / 4 := mul_one _

theorem commonMarginal_tendsto_integral
    {Ω Y Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] {ν : ℕ → ProbabilityMeasure (Ω × Y)}
    {ν₀ : ProbabilityMeasure (Ω × Y)} (hν : Tendsto ν atTop (𝓝 ν₀))
    (hmarg : ∀ B : Set Ω, MeasurableSet B →
      Tendsto (fun m => (ν m : Measure (Ω × Y)) (Prod.fst ⁻¹' B)) atTop (𝓝 (P B)))
    {ξ : Ω → Z} (hξm : Measurable ξ)
    (hξ : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Ω, IsClosed K ∧ P Kᶜ < ε ∧ ContinuousOn ξ K)
    (Φ : Z × Y →ᵇ ℝ) :
    Tendsto (fun m => ∫ p, Φ (ξ p.1, p.2) ∂(ν m : Measure (Ω × Y))) atTop
      (𝓝 (∫ p, Φ (ξ p.1, p.2) ∂(ν₀ : Measure (Ω × Y)))) := by
  set f : Ω × Y → ℝ := fun p => Φ (ξ p.1, p.2) with hf
  have hfm : Measurable f :=
    Φ.continuous.measurable.comp ((hξm.comp measurable_fst).prodMk measurable_snd)
  have hC : 0 ≤ ‖Φ‖ := norm_nonneg _
  have hfb : ∀ p, ‖f p‖ ≤ ‖Φ‖ := fun p => Φ.norm_coe_le_norm _
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ, hδη⟩ := cpm_delta_exists ‖Φ‖ η hC hη
  obtain ⟨K, hKc, hPK, hKξ⟩ := hξ (δ : ℝ≥0∞) (by exact_mod_cast hδ)
  have hSc : IsClosed (Prod.fst ⁻¹' K : Set (Ω × Y)) := hKc.preimage continuous_fst
  have hcont : ContinuousOn f (Prod.fst ⁻¹' K) :=
    Φ.continuous.comp_continuousOn (cpm_continuousOn (Y := Y) hKξ)
  let φ : (Prod.fst ⁻¹' K : Set (Ω × Y)) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f x) hcont.domRestrict ‖Φ‖
      (fun x => hfb x)
  obtain ⟨g, hgn, hgr⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed φ hSc
  have hgS : ∀ p ∈ (Prod.fst ⁻¹' K : Set (Ω × Y)), f p = g p := fun p hp =>
    (DFunLike.congr_fun hgr ⟨p, hp⟩).symm
  have hgb : ∀ p, ‖g p‖ ≤ ‖Φ‖ := fun p => by
    refine (g.norm_coe_le_norm p).trans ?_
    rw [hgn]
    exact (BoundedContinuousFunction.norm_le hC).2 fun x => hfb x
  have hgm : Measurable g := g.continuous.measurable
  have hreal : ∀ μ : Measure (Ω × Y), IsProbabilityMeasure μ →
      μ (Prod.fst ⁻¹' Kᶜ) ≤ δ → μ.real (Prod.fst ⁻¹' K)ᶜ ≤ δ := by
    intro μ _ h
    have := ENNReal.toReal_mono ENNReal.coe_ne_top h
    simpa [measureReal_def, Set.preimage_compl] using this
  have hdiff : ∀ μ : Measure (Ω × Y), IsProbabilityMeasure μ →
      μ (Prod.fst ⁻¹' Kᶜ) ≤ δ →
      |∫ p, f p ∂μ - ∫ p, g p ∂μ| ≤ η / 4 := by
    intro μ hμ h
    refine (cpm_integral_diff_le μ hfm hgm hfb hgb hSc.measurableSet hgS).trans ?_
    refine le_trans ?_ hδη
    exact mul_le_mul_of_nonneg_left (hreal μ hμ h) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν g) (η / 2) (by positivity)
  have hlim := cpm_marg_tendsto hmarg hKc
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ((hlim.eventually (gt_mem_nhds hPK)).mono fun _ h => h.le)
  have h0 : (ν₀ : Measure (Ω × Y)) (Prod.fst ⁻¹' Kᶜ) ≤ δ := by
    have hU : IsOpen (Prod.fst ⁻¹' Kᶜ : Set (Ω × Y)) := hKc.isOpen_compl.preimage continuous_fst
    have := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hU
    rw [hlim.liminf_eq] at this
    exact this.trans hPK.le
  refine ⟨max N₁ N₂, fun m hm => ?_⟩
  have h1 := hdiff _ inferInstance (hN₂ m (le_trans (le_max_right _ _) hm))
  have h2 := hdiff _ inferInstance h0
  have h3 := hN₁ m (le_trans (le_max_left _ _) hm)
  rw [Real.dist_eq] at h3 ⊢
  rw [abs_lt] at h3 ⊢
  rw [abs_le] at h1 h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end AhlbergHoffman.A2.PartD
