/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Endpoints.Common
public import AhlbergHoffman.A2.PartD.Route.NonAffine.SlopeLaw.TietzeLimit
public import AhlbergHoffman.A2.PartD.Route.EmpiricalMixture
public import AhlbergHoffman.A2.PartD.Route.EndpointFlowMass

/-!
# The squeeze error masses `η_{a,k} + η_{b,k}`

On the metric event `η_{s,k}` is Borel (the mass of a
Borel family of sets under the measurable kernel `ω ↦ M_0^ω`); its integrals against the mixtures converge
by the setwise marginal convergence, and decrease to `0` by the decrease of the masses `η_{s,k}` and dominated
convergence.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

theorem endpoints_mem_cyl_iff {ω : Config} {v : ℤ × ℤ} {s g : ℕ → ℤ × ℤ} {k : ℕ} :
    g ∈ cyl ω v (pathPrefix s k) ↔ g ∈ rays ω v ∧ ∀ i < k, g (i + 1) = s (i + 1) := by
  constructor
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun i hi => ?_⟩
    have := h i (by simpa [pathPrefix] using hi)
    simpa [pathPrefix] using this
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun i hi => ?_⟩
    have hi' : i < k := by simpa [pathPrefix] using hi
    simpa [pathPrefix] using h i hi'

/-- `η_{s,k}` is Borel on the metric event (set to `0` off it). -/
theorem measurable_etaStep_indicator (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : ∀ x k, Measurable fun ω => G ω x k) (k : ℕ) :
    Measurable ({ω : Config | IsMetricConfig ω}.indicator fun ω => etaStep M G ω k) := by
  classical
  have hG0 : Measurable fun ω => G ω 0 := measurable_pi_iff.2 (hG 0)
  let S : Set (Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) :=
    {p | p.2.1 ∈ rays p.1 0 ∧ (∀ i < k, p.2.1 (i + 1) = p.2.2 (i + 1)) ∧ p.2.1 ≠ p.2.2}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | p.2.1 ∈ rays p.1 0} :=
      (measurableSet_setOf_mem_rays 0).preimage
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h2 : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) |
        ∀ i < k, p.2.1 (i + 1) = p.2.2 (i + 1)} := by
      have : {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | ∀ i < k, p.2.1 (i + 1) = p.2.2 (i + 1)} =
          ⋂ i ∈ Finset.range k, {p | p.2.1 (i + 1) = p.2.2 (i + 1)} := by
        ext p; simp
      rw [this]
      refine Finset.measurableSet_biInter _ fun i _ => ?_
      exact measurableSet_eq_fun
        ((measurable_pi_apply (i + 1)).comp (measurable_fst.comp measurable_snd))
        ((measurable_pi_apply (i + 1)).comp (measurable_snd.comp measurable_snd))
    have h3 : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | p.2.1 ≠ p.2.2} :=
      by
      have : {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | p.2.1 ≠ p.2.2} =
          (⋂ i, {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | p.2.1 i = p.2.2 i})ᶜ := by
        ext p; simp [funext_iff]
      rw [this]
      refine (MeasurableSet.iInter fun i => ?_).compl
      exact measurableSet_eq_fun
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    exact h1.inter (h2.inter h3)
  have key := (measurable_splitMeasure_indicator M hM 0 hS).comp
    (measurable_id.prodMk hG0)
  have heq : ({ω : Config | IsMetricConfig ω}.indicator fun ω => etaStep M G ω k) =
      ({p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
        fun p => ((M p.1 0 {g' | (p.1, g', p.2) ∈ S} : ℝ≥0) : ℝ)) ∘ fun ω => (id ω, G ω 0) := by
    funext ω
    by_cases hω : IsMetricConfig ω
    · have hm : ω ∈ {ω : Config | IsMetricConfig ω} := hω
      have hm' : (ω, G ω 0) ∈ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} := hω
      simp only [Function.comp, indicator_of_mem hm, indicator_of_mem hm', etaStep, id]
      congr 3
      ext g
      simp only [S, Set.mem_sdiff, mem_singleton_iff, mem_ofPred_eq, endpoints_mem_cyl_iff]
      tauto
    · have hm : ω ∉ {ω : Config | IsMetricConfig ω} := hω
      have hm' : (ω, G ω 0) ∉ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} := hω
      rw [indicator_of_notMem hm]
      exact (indicator_of_notMem hm' _).symm
  rw [heq]
  exact key

end AhlbergHoffman.A2.PartD
