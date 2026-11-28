/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lusin's theorem on Polish spaces

A Borel map from a Polish space with a finite measure into a second-countable space is continuous
on a compact set whose complement has small measure.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

/-- **Lusin's theorem** on a Polish space: a Borel map into a second-countable space is continuous on a compact
set whose complement has measure less than `ε`. -/
theorem lusin_exists_isCompact_continuousOn
    {Ω Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure Ω) [IsFiniteMeasure μ] {ξ : Ω → Z} (hξ : Measurable ξ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set Ω, IsCompact K ∧ μ Kᶜ < ε ∧ ContinuousOn ξ K := by
  obtain ⟨U, hU⟩ := TopologicalSpace.exists_seq_basis Z
  have h2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h4 : 0 < ε / 2 / 2 := ENNReal.half_pos h2.ne'
  obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' h4.ne' ℕ
  have hA : ∀ n, MeasurableSet (ξ ⁻¹' U n) := fun n =>
    hξ (hU.isOpen (mem_range_self n)).measurableSet
  have hF : ∀ n, ∃ F, F ⊆ ξ ⁻¹' U n ∧ IsClosed F ∧ μ (ξ ⁻¹' U n \ F) < δ n := fun n =>
    (hA n).exists_isClosed_sdiff_lt (measure_ne_top _ _) (hδpos n).ne'
  have hG : ∀ n, ∃ G, G ⊆ (ξ ⁻¹' U n)ᶜ ∧ IsClosed G ∧ μ ((ξ ⁻¹' U n)ᶜ \ G) < δ n := fun n =>
    (hA n).compl.exists_isClosed_sdiff_lt (measure_ne_top _ _) (hδpos n).ne'
  choose F hFs hFc hFm using hF
  choose G hGs hGc hGm using hG
  set K₀ : Set Ω := ⋂ n, (F n ∪ G n) with hK₀
  have hK₀c : IsClosed K₀ := isClosed_iInter fun n => (hFc n).union (hGc n)
  have hK₀m : μ K₀ᶜ < ε / 2 := by
    have : K₀ᶜ ⊆ ⋃ n, ((ξ ⁻¹' U n \ F n) ∪ ((ξ ⁻¹' U n)ᶜ \ G n)) := by
      intro x hx
      simp only [hK₀, mem_compl_iff, mem_iInter, not_forall] at hx
      obtain ⟨n, hn⟩ := hx
      simp only [mem_union, not_or] at hn
      refine mem_iUnion.2 ⟨n, ?_⟩
      by_cases h : x ∈ ξ ⁻¹' U n
      · exact Or.inl ⟨h, hn.1⟩
      · exact Or.inr ⟨h, hn.2⟩
    calc μ K₀ᶜ ≤ μ (⋃ n, ((ξ ⁻¹' U n \ F n) ∪ ((ξ ⁻¹' U n)ᶜ \ G n))) := measure_mono this
      _ ≤ ∑' n, μ ((ξ ⁻¹' U n \ F n) ∪ ((ξ ⁻¹' U n)ᶜ \ G n)) := measure_iUnion_le _
      _ ≤ ∑' n, (δ n + δ n) := ENNReal.tsum_le_tsum fun n =>
          (measure_union_le _ _).trans (add_le_add (hFm n).le (hGm n).le)
      _ = ∑' n, δ n + ∑' n, δ n := ENNReal.tsum_add
      _ < ε / 2 / 2 + ε / 2 / 2 := ENNReal.add_lt_add hδsum hδsum
      _ = ε / 2 := ENNReal.add_halves _
  have hcont : ContinuousOn ξ K₀ := by
    rw [hU.continuousOn_iff]
    rintro t ⟨n, rfl⟩
    refine ⟨(G n)ᶜ, (hGc n).isOpen_compl, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff]
    constructor
    · rintro ⟨hx, hxK⟩
      refine ⟨fun hg => hGs n hg hx, hxK⟩
    · rintro ⟨hg, hxK⟩
      have := mem_iInter.1 hxK n
      rcases this with h | h
      · exact ⟨hFs n h, hxK⟩
      · exact absurd h hg
  obtain ⟨K, hKs, hKc, hKm⟩ :=
    hK₀c.measurableSet.exists_isCompact_sdiff_lt (measure_ne_top μ K₀) h2.ne'
  refine ⟨K, hKc, ?_, hcont.mono hKs⟩
  have : Kᶜ ⊆ K₀ᶜ ∪ (K₀ \ K) := by
    intro x hx
    by_cases h : x ∈ K₀
    · exact Or.inr ⟨h, hx⟩
    · exact Or.inl h
  calc μ Kᶜ ≤ μ K₀ᶜ + μ (K₀ \ K) := (measure_mono this).trans (measure_union_le _ _)
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hK₀m hKm
    _ = ε := ENNReal.add_halves _

theorem lusin_exists_isClosed_continuousOn
    {Ω Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure Ω) [IsFiniteMeasure μ] {ξ : Ω → Z} (hξ : Measurable ξ) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Ω, IsClosed K ∧ μ Kᶜ < ε ∧ ContinuousOn ξ K := by
  intro ε hε
  obtain ⟨K, hK, hm, hc⟩ := lusin_exists_isCompact_continuousOn μ hξ hε
  exact ⟨K, hK.isClosed, hm, hc⟩

end AhlbergHoffman.A2.PartD
