/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Infra.Lusin

/-!
# Lusin's property for almost everywhere measurable maps

A map into a second countable space that is only almost everywhere measurable still agrees with a
continuous map on a closed set of almost full measure.
-/

@[expose] public section

open MeasureTheory Set

open scoped ENNReal

namespace AhlbergHoffman.A2.PartD

theorem endsIccLusin_of_aemeasurable {Ω Z : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (μ : Measure Ω) [IsFiniteMeasure μ] {ξ : Ω → Z}
    (hξ : AEMeasurable ξ μ) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Ω, IsClosed K ∧ μ Kᶜ < ε ∧ ContinuousOn ξ K := by
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K₀, hK₀, hK₀m, hK₀c⟩ :=
    lusin_exists_isClosed_continuousOn μ hξ.measurable_mk (ε / 2) hε2
  obtain ⟨T, hTsub, hTm, hTnull⟩ := exists_measurable_superset_of_null
    (show μ {x | ξ x ≠ hξ.mk ξ x} = 0 from ae_iff.1 hξ.ae_eq_mk)
  have hTc : MeasurableSet Tᶜ := hTm.compl
  obtain ⟨K₁, hK₁sub, hK₁, hK₁m⟩ :=
    hTc.exists_isClosed_sdiff_lt (measure_ne_top μ _) hε2.ne'
  refine ⟨K₀ ∩ K₁, hK₀.inter hK₁, ?_, ?_⟩
  · have : (K₀ ∩ K₁)ᶜ ⊆ K₀ᶜ ∪ ((Tᶜ \ K₁) ∪ T) := by
      intro x hx
      by_cases h0 : x ∈ K₀
      · by_cases hT : x ∈ T
        · exact Or.inr (Or.inr hT)
        · have : x ∉ K₁ := fun h1 => hx ⟨h0, h1⟩
          exact Or.inr (Or.inl ⟨hT, this⟩)
      · exact Or.inl h0
    calc μ (K₀ ∩ K₁)ᶜ ≤ μ (K₀ᶜ ∪ ((Tᶜ \ K₁) ∪ T)) := measure_mono this
      _ ≤ μ K₀ᶜ + (μ (Tᶜ \ K₁) + μ T) :=
          (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ = μ K₀ᶜ + μ (Tᶜ \ K₁) := by rw [hTnull, add_zero]
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hK₀m hK₁m
      _ = ε := ENNReal.add_halves ε
  · refine (hK₀c.mono inter_subset_left).congr fun x hx => ?_
    have : x ∈ Tᶜ := hK₁sub hx.2
    by_contra hne
    exact this (hTsub hne)

end AhlbergHoffman.A2.PartD
