/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Endpoints.EtaStep

/-!
# The squeeze error masses against the mixtures

`∫ (η_{a,k} + η_{b,k}) dQ_m^# → E_P[η_{a,k} + η_{b,k}]` by the
setwise marginal convergence and boundedness, and `E_P[η_{a,k} + η_{b,k}] → 0` by the decrease of the masses
`η_{s,k}` and dominated convergence.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

private theorem endpoints_etaStep_bounds (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) (k : ℕ) :
    0 ≤ etaStep M G ω k ∧ etaStep M G ω k ≤ 1 := by
  refine ⟨NNReal.coe_nonneg _, ?_⟩
  unfold etaStep
  exact_mod_cast ProbabilityMeasure.apply_le_one (M ω 0) _

/-- **The squeeze error masses against the mixtures.** -/
theorem tendsto_integral_etaStep_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ}
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    (∀ k, Tendsto (fun m => ∫ x, (etaStep M Ga x.1 k + etaStep M Gb x.1 k)
        ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))))) atTop
      (𝓝 (∫ ω, (etaStep M Ga ω k + etaStep M Gb ω k) ∂P))) ∧
      Tendsto (fun k => ∫ ω, (etaStep M Ga ω k + etaStep M Gb ω k) ∂P) atTop (𝓝 0) := by
  classical
  set Qm : ℕ → Measure (Config × CocycleSpace) :=
    fun m => empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))) with hQm
  have hLφ : Tendsto (L ∘ φ) atTop atTop := hL.comp hφ.tendsto_atTop
  have hpos : ∀ m, 0 < (P.prod (uniformBox (L (φ m)))) (S (φ m)) := fun m =>
    lt_of_lt_of_le (by simpa using hqs) (hq _)
  have hprob : ∀ m, IsProbabilityMeasure (Qm m) := fun m =>
    isProbabilityMeasure_empMixture_proof P H hHm B hBm _ (hS _) (hpos m)
  have hmarg := tendsto_empMixture_marginal_proof P hP H hHm B hBm (L ∘ φ) hLφ (S ∘ φ)
    (fun m => hS _) hqs (fun m => hq _)
  have hGam : ∀ x k, Measurable fun ω => Ga ω x k := fun x j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp hGa.1.1)
  have hGbm : ∀ x k, Measurable fun ω => Gb ω x k := fun x j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp hGb.1.1)
  have hmetP := ae_isMetricConfig P hP
  let g : ℕ → Config → ℝ := fun k =>
    {ω : Config | IsMetricConfig ω}.indicator (fun ω => etaStep M Ga ω k) +
      {ω : Config | IsMetricConfig ω}.indicator (fun ω => etaStep M Gb ω k)
  have hgm : ∀ k, Measurable (g k) := fun k =>
    (measurable_etaStep_indicator M hM hGam k).add (measurable_etaStep_indicator M hM hGbm k)
  have hgeq : ∀ k ω, IsMetricConfig ω → g k ω = etaStep M Ga ω k + etaStep M Gb ω k := by
    intro k ω hω
    have hm : ω ∈ {ω : Config | IsMetricConfig ω} := hω
    simp only [g, Pi.add_apply, indicator_of_mem hm]
  have hgb : ∀ k ω, 0 ≤ g k ω ∧ g k ω ≤ 2 := by
    intro k ω
    by_cases hω : IsMetricConfig ω
    · rw [hgeq k ω hω]
      have h1 := endpoints_etaStep_bounds M Ga ω k
      have h2 := endpoints_etaStep_bounds M Gb ω k
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · have hm : ω ∉ {ω : Config | IsMetricConfig ω} := hω
      simp [g, indicator_of_notMem hm]
  have hQmetric : ∀ m, ∀ᵐ x ∂(Qm m), IsMetricConfig x.1 := fun m => by
    rw [ae_iff]
    simpa using tietze_empMixture_nonmetric_eq_zero P hP H hHm B hBm (S (φ m)) (L (φ m)) (hS (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m)))
  have hPeq : ∀ k, ∫ ω, (etaStep M Ga ω k + etaStep M Gb ω k) ∂P = ∫ ω, g k ω ∂P := fun k =>
    integral_congr_ae (by filter_upwards [hmetP] with ω hω using (hgeq k ω hω).symm)
  refine ⟨fun k => ?_, ?_⟩
  · have : ∀ m, IsProbabilityMeasure ((Qm m).map (Prod.fst : Config × CocycleSpace → Config)) :=
      fun m => by
        have := hprob m
        exact inferInstance
    have h1 := endpoints_tendsto_integral_of_setwise
      (fun m => (Qm m).map (Prod.fst : Config × CocycleSpace → Config)) P
      (fun A hA => by
        simp only [Measure.map_apply measurable_fst hA]
        exact hmarg A hA) (hgm k) (C := 2) (hgb k)
    rw [hPeq k]
    refine h1.congr fun m => ?_
    rw [integral_map measurable_fst.aemeasurable (hgm k).aestronglyMeasurable]
    refine (integral_congr_ae ?_).symm
    filter_upwards [hQmetric m] with x hx using (hgeq k x.1 hx).symm
  · have hlim : Tendsto (fun k => ∫ ω, g k ω ∂P) atTop (𝓝 0) := by
      have := tendsto_integral_of_dominated_convergence (μ := P) (F := g) (f := fun _ => (0 : ℝ))
        (fun _ => (2 : ℝ)) (fun k => (hgm k).aestronglyMeasurable) (integrable_const _)
        (fun k => Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [(hgb k ω).1], (hgb k ω).2⟩)
        (by
          filter_upwards [hmetP, hGa.1.2.1, hGb.1.2.1] with ω hω hra hrb
          have h1 := (tendsto_splitMeasure_cyl_diff_proof (m := M ω 0) (hra 0)).2
          have h2 := (tendsto_splitMeasure_cyl_diff_proof (m := M ω 0) (hrb 0)).2
          have h3 := (NNReal.tendsto_coe.2 h1).add (NNReal.tendsto_coe.2 h2)
          rw [show ((0 : ℝ≥0) : ℝ) + ((0 : ℝ≥0) : ℝ) = 0 by simp] at h3
          exact h3.congr fun k => (hgeq k ω hω).symm)
      simpa using this
    exact hlim.congr fun k => (hPeq k).symm

end AhlbergHoffman.A2.PartD
