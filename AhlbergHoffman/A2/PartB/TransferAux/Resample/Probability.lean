/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Input

/-! # Probability-one limits for the input cutoff events -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.Transfer

theorem tendsto_measure_compl_zero (P : Measure Config) [IsProbabilityMeasure P]
    {S : ℕ → Set Config} (hS : ∀ n, MeasurableSet (S n))
    (hlim : Tendsto (fun n => P (S n)) atTop (𝓝 1)) :
    Tendsto (fun n => P (S n)ᶜ) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.sub
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ENNReal)) atTop (𝓝 1))
    hlim (Or.inl ENNReal.one_ne_top)
  have heq (n : ℕ) : P (S n)ᶜ = 1 - P (S n) := by
    rw [measure_compl (hS n) (measure_ne_top P _), measure_univ]
  simpa only [heq, tsub_self] using h

theorem tendsto_measure_inter_one (P : Measure Config) [IsProbabilityMeasure P]
    {S T : ℕ → Set Config} (hS : ∀ n, MeasurableSet (S n)) (hT : ∀ n, MeasurableSet (T n))
    (hlimS : Tendsto (fun n => P (S n)) atTop (𝓝 1))
    (hlimT : Tendsto (fun n => P (T n)) atTop (𝓝 1)) :
    Tendsto (fun n => P (S n ∩ T n)) atTop (𝓝 1) := by
  have hzero := (tendsto_measure_compl_zero P hS hlimS).add
    (tendsto_measure_compl_zero P hT hlimT)
  have hcompl : Tendsto (fun n => P (S n ∩ T n)ᶜ) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ENNReal)) atTop (𝓝 0))
      (by simpa only [add_zero] using hzero) (fun _ => zero_le)
      (fun n => (by simpa only [compl_inter] using measure_union_le (μ := P) (S n)ᶜ (T n)ᶜ))
  have h := ENNReal.Tendsto.sub
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ENNReal)) atTop (𝓝 1))
    hcompl (Or.inl ENNReal.one_ne_top)
  have heq (n : ℕ) : 1 - P (S n ∩ T n)ᶜ = P (S n ∩ T n) := by
    rw [← measure_univ (μ := P), ← measure_compl ((hS n).inter (hT n)).compl
      (measure_ne_top P _), compl_compl]
  simpa only [heq, tsub_zero] using h

/-- On the domain where the selected path is a ray in a metric
configuration, the annular eligibility cutoff has probability tending to one. -/
theorem exists_inputCutoff_events (P : Measure Config) [IsProbabilityMeasure P]
    {h : Config → ℕ → ℤ × ℤ} (hh : Measurable h) {D : Set Config} (hD : MeasurableSet D)
    {v x : ℤ × ℤ} (hmetric : ∀ ω ∈ D, IsMetricConfig ω)
    (hray : ∀ ω ∈ D, h ω ∈ rays ω v) (m : ℕ) {t δ γ : ℝ}
    (hδ : 0 < δ) (hγ : 0 ≤ γ) :
    ∃ K : ℕ → Set Config, (∀ n, MeasurableSet (K n)) ∧
      Tendsto (fun n => P (K n)) atTop (𝓝 1) ∧
      ∀ n ω, ω ∈ D ∩ K n ∩ heavyEvent t γ n → ω ∈ inputCountEvent h v x m t δ γ n := by
  let K : ℕ → Set Config := fun n => {ω | ∀ r ≥ n,
    ω ∈ D → ω ∈ heavyEvent t γ r → ω ∈ inputCountEvent h v x m t δ γ r}
  have hK (n : ℕ) : MeasurableSet (K n) := by
    apply measurableSet_all
    intro r
    apply measurableSet_imp (measurableSet_const_pred (n ≤ r))
    exact measurableSet_imp hD (measurableSet_imp (measurableSet_heavyEvent t γ r)
      (measurableSet_inputCountEvent hh v x m t δ γ r))
  have hmono : Monotone K := by
    intro n n' hnn' ω hω r hr
    exact hω r (hnn'.trans hr)
  have hcover : (⋃ n, K n) = univ := by
    apply eq_univ_of_forall
    intro ω
    by_cases hω : ω ∈ D
    · obtain ⟨N, hN⟩ := eventually_atTop.1
        (eventually_inputCountEvent (hmetric ω hω) (hray ω hω) m hδ hγ)
      exact mem_iUnion.2 ⟨N, fun r hr _ => hN r hr⟩
    · exact mem_iUnion.2 ⟨0, fun _ _ hDω => (hω hDω).elim⟩
  refine ⟨K, hK, ?_, ?_⟩
  · have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
    simpa only [Function.comp_def, hcover, measure_univ] using hlim
  · intro n ω hω
    exact hω.1.2 n le_rfl hω.1.1 hω.2

end AhlbergHoffman.A2.PartB.Transfer
