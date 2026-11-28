/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.WeakLimit

/-! # Measure comparison and compactness for the modification coupling -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace AhlbergHoffman.A2.PartA.Modification

section Comparison

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [PseudoMetrizableSpace Y]

/-- Nonnegative bounded continuous tests determine order on finite measures. -/
theorem measure_le_of_lintegral_bcf_le (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : Y →ᵇ ℝ≥0, ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν) : μ ≤ ν := by
  have hclosed (K : Set Y) (hK : IsClosed K) : μ K ≤ ν K :=
    le_of_tendsto_of_tendsto' (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK μ)
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK ν) (fun n => h (hK.apprSeq n))
  apply Measure.le_iff.2
  intro S hS
  rw [hS.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
  exact iSup_le fun K => iSup_le fun hKS => iSup_le fun hK =>
    (hclosed K hK).trans (measure_mono hKS)

/-- Order persists under simultaneous weak convergence of finite measures. -/
theorem measure_le_of_tendsto {μ ν : ℕ → FiniteMeasure Y} {μ₀ ν₀ : FiniteMeasure Y}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (hν : Tendsto ν atTop (𝓝 ν₀))
    (hle : ∀ n, (μ n : Measure Y) ≤ (ν n : Measure Y)) :
    (μ₀ : Measure Y) ≤ (ν₀ : Measure Y) := by
  apply measure_le_of_lintegral_bcf_le
  intro f
  exact le_of_tendsto_of_tendsto'
    (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 hμ f)
    (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 hν f)
    (fun n => lintegral_mono' (hle n) le_rfl)

/-- A continuous marginal retains a uniform domination constant in the limit. -/
theorem map_le_smul_of_tendsto
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ : ℕ → ProbabilityMeasure Z} {μ₀ : ProbabilityMeasure Z}
    {ν : ℕ → ProbabilityMeasure Y} {ν₀ : ProbabilityMeasure Y}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (hν : Tendsto ν atTop (𝓝 ν₀))
    {f : Z → Y} (hf : Continuous f) (c : ℝ≥0)
    (hle : ∀ n, (μ n : Measure Z).map f ≤ c • (ν n : Measure Y)) :
    (μ₀ : Measure Z).map f ≤ c • (ν₀ : Measure Y) := by
  have hμ' := ProbabilityMeasure.toFiniteMeasure_continuous.tendsto μ₀ |>.comp hμ
  have hν' := ProbabilityMeasure.toFiniteMeasure_continuous.tendsto ν₀ |>.comp hν
  have hsmul : Tendsto (fun n => c • (ν n).toFiniteMeasure) atTop
      (𝓝 (c • ν₀.toFiniteMeasure)) := tendsto_const_nhds.smul hν'
  exact measure_le_of_tendsto
    (FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ' hf)
    hsmul (fun n => hle n)

end Comparison

/-- A subprobability losing less than half the mass of `E` retains more than half
that mass after restricting its first coordinate to `E`. -/
theorem restrict_fst_mass_gt_half
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (J : Measure (Y × Y)) [IsFiniteMeasure J] (hfst : J.map Prod.fst ≤ ν)
    (E : Set Y) (hE : MeasurableSet E) (δ : ℝ≥0∞)
    (hδ : δ < ν E / 2) (hmass : 1 < J univ + δ) :
    ν E / 2 < (J.restrict (Prod.fst ⁻¹' E)) univ := by
  rw [Measure.restrict_apply_univ]
  let M := J.map Prod.fst
  have hME : M E = J (Prod.fst ⁻¹' E) := Measure.map_apply measurable_fst hE
  have hMc : M Eᶜ ≤ ν Eᶜ := hfst _
  have hMu : M univ = J univ := by
    change (J.map Prod.fst) univ = J univ
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  have hsplit : M E + M Eᶜ = J univ := (measure_add_measure_compl hE).trans hMu
  by_contra! hle
  rw [← hME] at hle
  have hsum : M E + δ < ν E := by
    exact (ENNReal.add_lt_add_of_le_of_lt (measure_ne_top M E) hle hδ).trans_eq
      (ENNReal.add_halves (ν E))
  have htotal : J univ + δ < 1 := by
    rw [← hsplit]
    calc M E + M Eᶜ + δ = M E + δ + M Eᶜ := by ac_rfl
      _ ≤ M E + δ + ν Eᶜ := add_le_add le_rfl hMc
      _ < ν E + ν Eᶜ := ENNReal.add_lt_add_right (measure_ne_top ν Eᶜ) hsum
      _ = 1 := by rw [measure_add_measure_compl hE, measure_univ]
  exact htotal.not_gt hmass

section Tightness

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

/-- A family dominated by a fixed finite multiple of a tight family is tight. -/
theorem isTightMeasureSet_of_le_smul {S T : Set (Measure Y)} (hT : IsTightMeasureSet T)
    (c : ℝ≥0) (hle : ∀ μ ∈ S, ∃ ν ∈ T, μ ≤ c • ν) : IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT ⊢
  intro ε hε
  obtain ⟨a, ha0, haε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have ha0' : 0 < a := by exact_mod_cast ha0
  let δ : ℝ≥0 := a / (c + 1)
  have hδ : 0 < (δ : ℝ≥0∞) := by
    exact_mod_cast (div_pos ha0' (by positivity : 0 < c + 1))
  obtain ⟨K, hK, hKT⟩ := hT δ hδ
  refine ⟨K, hK, fun μ hμ => ?_⟩
  obtain ⟨ν, hν, hμν⟩ := hle μ hμ
  calc μ Kᶜ ≤ (c • ν) Kᶜ := hμν _
    _ = (c : ℝ≥0∞) * ν Kᶜ := by simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    _ ≤ (c : ℝ≥0∞) * δ := mul_le_mul le_rfl (hKT ν hν) bot_le bot_le
    _ ≤ a := by
      norm_cast
      change c * (a / (c + 1)) ≤ a
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < c + 1)]
      rw [mul_comm c a, mul_add, mul_one]
      exact le_add_of_nonneg_right (show 0 ≤ a from zero_le)
    _ ≤ ε := haε.le

end Tightness

/-- Uniform domination of both marginals supplies a convergent joint subsequence. -/
theorem exists_joint_subseq_of_marginal_bounds
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [PolishSpace Y]
    (μ : ℕ → ProbabilityMeasure (Y × Y)) (ν : ℕ → ProbabilityMeasure Y)
    (hν : IsTightMeasureSet (range fun n => (ν n : Measure Y)))
    (a b : ℝ≥0)
    (hfst : ∀ n, (μ n : Measure (Y × Y)).map Prod.fst ≤ a • (ν n : Measure Y))
    (hsnd : ∀ n, (μ n : Measure (Y × Y)).map Prod.snd ≤ b • (ν n : Measure Y)) :
    ∃ (κ : ProbabilityMeasure (Y × Y)) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun n => μ (ψ n)) atTop (𝓝 κ) := by
  apply WeakLimit.exists_subseq_tendsto_of_isTightMeasureSet
  apply IsTightMeasureSet.prodMk
  · apply isTightMeasureSet_of_le_smul hν a
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨ν n, ⟨n, rfl⟩, hfst n⟩
  · apply isTightMeasureSet_of_le_smul hν b
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨ν n, ⟨n, rfl⟩, hsnd n⟩

end AhlbergHoffman.A2.PartA.Modification
