/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.TranslationErgodic
public import AhlbergHoffman.A2.Shape.Basic

/-!
# Invariant full events and the zero-one law for null-measurable invariant sets

A null-measurable set almost invariant under every lattice shift agrees almost everywhere with a
Borel set invariant under every shift (the intersection of its shifts), so full-group ergodicity
gives a zero-one law for it; and a single full event contains an invariant measurable full event.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman.A2

/-- The intersection of all shifts of a set is invariant. -/
private theorem partD_iInter_shift_invariant (B₀ : Set Config) (w : ℤ × ℤ) :
    latticeShift w ⁻¹' (⋂ z : ℤ × ℤ, latticeShift z ⁻¹' B₀) =
      ⋂ z : ℤ × ℤ, latticeShift z ⁻¹' B₀ := by
  ext ω
  simp only [mem_preimage, mem_iInter]
  constructor
  · intro h z
    have := h (z - w)
    rwa [latticeShift_latticeShift, show w + (z - w) = z by abel] at this
  · intro h z
    rw [latticeShift_latticeShift]
    exact h _

theorem exists_measurableSet_invariant_ae_eq {P : Measure Config}
    (hP : IsTranslationInvariant P) {A : Set Config} (hA : NullMeasurableSet A P)
    (hinv : ∀ z : ℤ × ℤ, latticeShift z ⁻¹' A =ᵐ[P] A) :
    ∃ B : Set Config, MeasurableSet B ∧ (∀ z : ℤ × ℤ, latticeShift z ⁻¹' B = B) ∧
      B =ᵐ[P] A := by
  obtain ⟨B₀, -, hB₀, hB₀A⟩ := hA.exists_measurable_superset_ae_eq
  refine ⟨⋂ z : ℤ × ℤ, latticeShift z ⁻¹' B₀,
    MeasurableSet.iInter fun z => hB₀.preimage (measurable_latticeShift z),
    partD_iInter_shift_invariant B₀, ?_⟩
  have h : ∀ z : ℤ × ℤ, latticeShift z ⁻¹' B₀ =ᵐ[P] A := fun z =>
    ((hP z).quasiMeasurePreserving.preimage_ae_eq hB₀A).trans (hinv z)
  rw [Filter.eventuallyEqSet_iff]
  have := (ae_all_iff).2 fun z => (Filter.eventuallyEqSet_iff.1 (h z))
  filter_upwards [this] with ω hω
  simp only [mem_iInter, mem_preimage]
  constructor
  · intro hz
    exact (hω 0).1 (hz 0)
  · intro hA' z
    exact (hω z).2 hA'

theorem measure_eq_zero_or_one_of_nullMeasurableSet {P : Measure Config}
    [IsProbabilityMeasure P] (hP : IsTranslationErgodic P) {A : Set Config}
    (hA : NullMeasurableSet A P) (hinv : ∀ z : ℤ × ℤ, latticeShift z ⁻¹' A =ᵐ[P] A) :
    P A = 0 ∨ P A = 1 := by
  obtain ⟨B, hB, hBi, hBA⟩ := exists_measurableSet_invariant_ae_eq hP.1 hA hinv
  rw [← measure_congr hBA]
  exact hP.2 B hB hBi

theorem exists_invariant_measurableSet_of_ae {P : Measure Config}
    (hP : IsTranslationInvariant P) {p : Config → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      (∀ z : ℤ × ℤ, latticeShift z ⁻¹' E = E) ∧ ∀ ω ∈ E, p ω := by
  set E₀ : Set Config := (toMeasurable P {ω | ¬ p ω})ᶜ with hE₀
  have hE₀m : MeasurableSet E₀ := (measurableSet_toMeasurable _ _).compl
  have hnull : P E₀ᶜ = 0 := by
    rw [hE₀, compl_compl, measure_toMeasurable]; exact hp
  have hsub : ∀ ω ∈ E₀, p ω := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  refine ⟨⋂ z : ℤ × ℤ, latticeShift z ⁻¹' E₀,
    MeasurableSet.iInter fun z => hE₀m.preimage (measurable_latticeShift z),
    ?_, partD_iInter_shift_invariant E₀, ?_⟩
  · rw [compl_iInter, measure_iUnion_null_iff]
    intro z
    rw [← preimage_compl]
    exact (hP z).quasiMeasurePreserving.preimage_null hnull
  · intro ω hω
    have := mem_iInter.1 hω 0
    exact hsub _ (by simpa only [mem_preimage, latticeShift_zero] using this)

end AhlbergHoffman.A2.PartD
