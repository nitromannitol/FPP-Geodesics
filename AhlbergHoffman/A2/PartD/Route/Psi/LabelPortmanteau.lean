/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Infra.CommonPortmanteau
public import AhlbergHoffman.A2.PartD.Infra.Lusin

/-!
# Common-marginal Portmanteau for Borel labels, and the atomless mean

Closed and open Portmanteau inequalities for the pushforward `p ↦ (ξ p.1, p.2)` with a Borel
label `ξ` in a countable discrete space, when the first marginals are constant; and the fact that
an atomless law carried by `[c, d]` has its mean in `(c, d)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartD

private theorem lp_marg {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) {νs : ℕ → ProbabilityMeasure (Ω × Y)}
    (hmarg : ∀ m, (νs m : Measure (Ω × Y)).map Prod.fst = P) (B : Set Ω)
    (hB : MeasurableSet B) :
    Tendsto (fun m => (νs m : Measure (Ω × Y)) (Prod.fst ⁻¹' B)) atTop (𝓝 (P B)) := by
  have : ∀ m, (νs m : Measure (Ω × Y)) (Prod.fst ⁻¹' B) = P B := fun m => by
    rw [← hmarg m, Measure.map_apply measurable_fst hB]
  simp only [this]
  exact tendsto_const_nhds

theorem measure_le_liminf_of_isOpen_label {Ω Y Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace Z] [DiscreteTopology Z] [Countable Z] [MeasurableSpace Z]
    [BorelSpace Z] (P : Measure Ω) [IsProbabilityMeasure P] {νs : ℕ → ProbabilityMeasure (Ω × Y)}
    {ν : ProbabilityMeasure (Ω × Y)} (hν : Tendsto νs atTop (𝓝 ν))
    (hmarg : ∀ m, (νs m : Measure (Ω × Y)).map Prod.fst = P)
    {ξ : Ω → Z} (hξ : Measurable ξ) {O : Set (Z × Y)} (hO : IsOpen O) :
    (ν : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ O} ≤
      atTop.liminf (fun m => (νs m : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ O}) :=
  commonMarginal_le_liminf_measure P hν (lp_marg P hmarg)
    (lusin_exists_isClosed_continuousOn P hξ) hO

theorem ae_mem_of_tendsto_measure_closed {Ω Y Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace Z] [DiscreteTopology Z] [Countable Z] [MeasurableSpace Z]
    [BorelSpace Z] (P : Measure Ω) [IsProbabilityMeasure P] {νs : ℕ → ProbabilityMeasure (Ω × Y)}
    {ν : ProbabilityMeasure (Ω × Y)} (hν : Tendsto νs atTop (𝓝 ν))
    (hmarg : ∀ m, (νs m : Measure (Ω × Y)).map Prod.fst = P)
    {ξ : Ω → Z} (hξ : Measurable ξ) {F : Set (Z × Y)} (hF : IsClosed F)
    (hlim : Tendsto (fun m => (νs m : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ F}) atTop (𝓝 1)) :
    ∀ᵐ p ∂(ν : Measure (Ω × Y)), (ξ p.1, p.2) ∈ F := by
  have h1 := commonMarginal_limsup_measure_le P hν (lp_marg P hmarg)
    (lusin_exists_isClosed_continuousOn P hξ) hF
  rw [hlim.limsup_eq] at h1
  have hmeas : MeasurableSet {p : Ω × Y | (ξ p.1, p.2) ∈ F} :=
    (hξ.comp measurable_fst |>.prodMk measurable_snd) hF.measurableSet
  have hp : (ν : Measure (Ω × Y)) {p | (ξ p.1, p.2) ∈ F} = 1 :=
    le_antisymm prob_le_one h1
  rw [ae_iff]
  have := (prob_compl_eq_zero_iff hmeas).2 hp
  exact this

private theorem lp_lt_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Ψ : Ω → ℝ} (hint : Integrable Ψ μ) {c : ℝ}
    (hge : ∀ᵐ p ∂μ, c ≤ Ψ p) (hne : ∀ᵐ p ∂μ, Ψ p ≠ c) : c < ∫ p, Ψ p ∂μ := by
  have hnn : 0 ≤ᵐ[μ] fun p => Ψ p - c := by
    filter_upwards [hge] with p hp using sub_nonneg.2 hp
  have hi : Integrable (fun p => Ψ p - c) μ := hint.sub (integrable_const c)
  have hpos := (integral_pos_iff_support_of_nonneg_ae hnn hi).2 (by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have hz : ∀ᵐ p ∂μ, p ∉ Function.support fun p => Ψ p - c := measure_eq_zero_iff_ae_notMem.1 h0
    have hf : ∀ᵐ p ∂μ, False := by
      filter_upwards [hz, hne] with p h1 h2
      exact h2 (by simpa [Function.mem_support, sub_eq_zero] using h1)
    have := (ae_iff.1 hf)
    simp at this)
  rw [integral_sub hint (integrable_const c)] at hpos
  simp at hpos
  linarith

theorem integral_mem_Ioo_of_noAtoms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Ψ : Ω → ℝ} (hΨm : Measurable Ψ) {c d : ℝ}
    (hsupp : (μ.map Ψ) (Icc c d)ᶜ = 0) (hatom : ∀ x : ℝ, (μ.map Ψ) {x} = 0) :
    (∫ p, Ψ p ∂μ) ∈ Ioo c d := by
  have hae : ∀ᵐ p ∂μ, Ψ p ∈ Icc c d := by
    rw [Measure.map_apply (μ := μ) hΨm (measurableSet_Icc (a := c) (b := d)).compl] at hsupp
    rw [ae_iff]
    exact hsupp
  have hint : Integrable Ψ μ := by
    refine Integrable.of_bound (C := |c| + |d|) hΨm.aestronglyMeasurable ?_
    filter_upwards [hae] with p hp
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> cases abs_cases c <;> cases abs_cases d <;> linarith [hp.1, hp.2]
  have hne : ∀ x : ℝ, ∀ᵐ p ∂μ, Ψ p ≠ x := fun x => by
    have := hatom x
    rw [Measure.map_apply (μ := μ) hΨm (measurableSet_singleton x)] at this
    rw [ae_iff]
    convert this using 2
    ext p; simp
  refine ⟨lp_lt_integral μ hint (by filter_upwards [hae] with p hp using hp.1) (hne c), ?_⟩
  have := lp_lt_integral μ (Ψ := fun p => -Ψ p) (hint.neg : Integrable (fun p => -Ψ p) μ) (c := -d)
    (by filter_upwards [hae] with p hp using neg_le_neg hp.2)
    (by filter_upwards [hne d] with p hp h using hp (neg_inj.1 h))
  simp only [integral_neg] at this
  linarith

end AhlbergHoffman.A2.PartD
