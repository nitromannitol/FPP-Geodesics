/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.S5S10
public import AhlbergHoffman.A2.PartD.Route.NonAffine.MixtureLimit.EmpPoint

/-!
# Common lemmas for the endpoint cut masses

Setwise convergence of marginals gives convergence of integrals of bounded Borel functions; the
squeeze mass `η_{s,k}` is Borel on the metric event.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

/-- Setwise convergence of probability measures gives convergence of the integrals of a bounded
nonnegative Borel function (layer cake and dominated convergence). -/
theorem endpoints_tendsto_integral_of_setwise {α : Type*} [MeasurableSpace α]
    (μs : ℕ → Measure α) (μ : Measure α) [∀ m, IsProbabilityMeasure (μs m)]
    [IsProbabilityMeasure μ]
    (h : ∀ A : Set α, MeasurableSet A → Tendsto (fun m => μs m A) atTop (𝓝 (μ A)))
    {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, 0 ≤ g x ∧ g x ≤ C) :
    Tendsto (fun m => ∫ x, g x ∂(μs m)) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hint : ∀ ν : Measure α, IsProbabilityMeasure ν →
      ∫ x, g x ∂ν = (∫⁻ t in Ioi (0 : ℝ), ν {a | t < g a}).toReal := by
    intro ν hν
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (hC x).1)
      hg.aestronglyMeasurable,
      lintegral_eq_lintegral_meas_lt ν (Eventually.of_forall fun x => (hC x).1) hg.aemeasurable]
  have hbound : ∀ ν : Measure α, IsProbabilityMeasure ν → ∀ t : ℝ,
      ν {a | t < g a} ≤ (Iio C).indicator (fun _ => (1 : ℝ≥0∞)) t := by
    intro ν hν t
    by_cases ht : t < C
    · rw [indicator_of_mem (show t ∈ Iio C from ht)]
      exact prob_le_one
    · rw [indicator_of_notMem (show t ∉ Iio C from ht)]
      have : {a | t < g a} = ∅ := by
        ext a
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact le_trans (hC a).2 (not_lt.1 ht)
      simp [this]
  have hbd : ∫⁻ t in Ioi (0 : ℝ), (Iio C).indicator (fun _ => (1 : ℝ≥0∞)) t ≠ ⊤ := by
    rw [lintegral_indicator measurableSet_Iio]
    simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      one_mul]
    rw [Measure.restrict_apply measurableSet_Iio]
    rw [show Iio C ∩ Ioi 0 = Ioo 0 C from by ext x; simp [and_comm]]
    simp
  have hfin : ∫⁻ t in Ioi (0 : ℝ), μ {a | t < g a} ≠ ⊤ :=
    ne_top_of_le_ne_top hbd (lintegral_mono fun t => hbound μ inferInstance t)
  have hlim : Tendsto (fun m => ∫⁻ t in Ioi (0 : ℝ), μs m {a | t < g a}) atTop
      (𝓝 (∫⁻ t in Ioi (0 : ℝ), μ {a | t < g a})) := by
    refine tendsto_lintegral_of_dominated_convergence
      ((Iio C).indicator (fun _ => (1 : ℝ≥0∞))) ?_ ?_ hbd ?_
    · intro m
      have : Antitone fun t : ℝ => μs m {a | t < g a} := fun s t hst =>
        measure_mono fun a ha => lt_of_le_of_lt hst ha
      exact this.measurable
    · intro m
      exact Eventually.of_forall (hbound (μs m) inferInstance)
    · exact Eventually.of_forall fun t =>
        h _ (measurableSet_lt measurable_const hg)
  rw [hint μ inferInstance]
  exact ((ENNReal.tendsto_toReal hfin).comp hlim).congr fun m =>
    (hint (μs m) inferInstance).symm

end AhlbergHoffman.A2.PartD
