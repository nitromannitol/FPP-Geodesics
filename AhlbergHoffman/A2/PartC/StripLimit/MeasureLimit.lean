/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.StripLimit.Finite

/-! # A stationary weak limit with positive marked-root probability -/

@[expose] public noncomputable section

open Set SimpleGraph MeasureTheory Filter
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC.StripLimit

theorem limit_preserving {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationInvariant P) (ξ : Vertex) (u v : ℕ → Vertex)
    {ν : ProbabilityMeasure State}
    (hν : Tendsto (fun k => law P ξ (u k) (v k)) atTop (𝓝 ν)) :
    MeasurePreserving (shift (rotZ ξ)) (ν : Measure State) (ν : Measure State) ∧
      MeasurePreserving (Prod.fst : State → Config) (ν : Measure State) P := by
  constructor
  · refine ⟨(continuous_shift _).measurable, ?_⟩
    have he := WeakLimit.map_eq_self_of_tendsto hν (continuous_shift _)
      (ε := fun _ => 0) tendsto_const_nhds (fun k A hA => by
        rw [(law_shift P hP ξ (u k) (v k)).measure_preimage hA.nullMeasurableSet, add_zero])
    have hh := congrArg (fun m : ProbabilityMeasure State => (m : Measure State)) he
    simpa only [ProbabilityMeasure.toMeasure_map] using hh
  · refine ⟨measurable_fst, ?_⟩
    have he := WeakLimit.map_eq_of_tendsto hν continuous_fst (κ := ⟨P, inferInstance⟩)
      (fun k => by
        apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_map]
        exact law_fst P ξ (u k) (v k))
    have hh := congrArg (fun m : ProbabilityMeasure Config => (m : Measure Config)) he
    simpa only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk] using hh

theorem exists_stationary_limit (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (ξ : Vertex) (u v : ℕ → Vertex) {p : ℝ}
    (hfreq : ∃ᶠ k in atTop, ENNReal.ofReal p ≤
      P {ω | 0 ∈ geoSet ω (u k) (v k) ∧ geoSet ω (u k) (v k) ⊆ strip ξ (u k) (v k)}) :
    ∃ (ν : ProbabilityMeasure State) (t : ℕ → ℕ), StrictMono t ∧
      Tendsto (fun k => law P ξ (u (t k)) (v (t k))) atTop (𝓝 ν) ∧
      MeasurePreserving (shift (rotZ ξ)) (ν : Measure State) (ν : Measure State) ∧
      MeasurePreserving (Prod.fst : State → Config) (ν : Measure State) P ∧
      ENNReal.ofReal p ≤ (ν : Measure State) {w | 0 ∈ active w} := by
  obtain ⟨s, hs, hprob⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨ν, t, ht, hν⟩ := WeakLimit.exists_subseq_tendsto_of_isTightMeasureSet
    (fun k => law P ξ (u (s k)) (v (s k)))
    (tight_of_fst P _ (fun k => law_fst P ξ (u (s k)) (v (s k))))
  obtain ⟨hshift, hfst⟩ := limit_preserving hP.ergodic.1 ξ (u ∘ s ∘ t) (v ∘ s ∘ t) hν
  refine ⟨ν, s ∘ t, hs.comp ht, hν, hshift, hfst, ?_⟩
  have hm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν
    (E := {w | 0 ∈ active w})
    (by simp only [(isClopen_active 0).frontier_eq, measure_empty])
  apply ge_of_tendsto' hm
  intro k
  rw [law_active_zero P hP]
  exact hprob (t k)

end AhlbergHoffman.A2.PartC.StripLimit
