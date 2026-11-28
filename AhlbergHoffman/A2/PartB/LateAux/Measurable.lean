/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Config
public import AhlbergHoffman.Infra.Analytic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Measurable good-source events and fixed cutoffs

The measurable-event steps of the late-witness lemma. Existence of a class ray with the property is a universally
measurable projection. Restricting a positive event by countably many cutoffs
that cover it almost surely leaves positive measure for some fixed cutoff.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.Late

/-- The good-source event is completed-measurable; no Borel projection assertion is needed. -/
theorem nullMeasurableSet_has_class_property (P : Measure Config) [SFinite P]
    (C Pr : Config → Set (ℕ → ℤ × ℤ))
    (hCm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ C p.1})
    (hPm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ Pr p.1})
    (x : ℤ × ℤ) :
    NullMeasurableSet {ω | ∃ g ∈ C ω, g 0 = x ∧ g ∈ Pr ω} P := by
  have hroot : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 0 = x} :=
    measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_snd) measurable_const
  have hproj := nullMeasurableSet_image_fst (hCm.inter (hroot.inter hPm)) P
  convert hproj using 1
  ext ω
  constructor
  · rintro ⟨g, hgC, hg0, hgP⟩
    exact ⟨(ω, g), ⟨hgC, hg0, hgP⟩, rfl⟩
  · rintro ⟨⟨ω', g⟩, ⟨hgC, hg0, hgP⟩, he⟩
    change ω' = ω at he
    subst ω'
    exact ⟨g, hgC, hg0, hgP⟩

/-- At least one countable cutoff retains a positive part of an almost-surely covered event. -/
theorem exists_pos_measure_inter_of_ae_cover {P : Measure Config}
    {A : Set Config} {B : ℕ → Set Config} (hpos : 0 < P A)
    (hcover : ∀ᵐ ω ∂P, ω ∈ A → ∃ n, ω ∈ B n) :
    ∃ n, 0 < P (A ∩ B n) := by
  by_contra h
  have hnull : ∀ n, P (A ∩ B n) = 0 := by
    intro n
    exact le_antisymm (not_lt.mp (fun hn => h ⟨n, hn⟩)) bot_le
  have hall : ∀ᵐ ω ∂P, ∀ n, ω ∉ A ∩ B n := by
    apply ae_all_iff.mpr
    intro n
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull n
  have hAnull : ∀ᵐ ω ∂P, ω ∉ A := by
    filter_upwards [hcover, hall] with ω hcov hnone hA
    obtain ⟨n, hn⟩ := hcov hA
    exact hnone n ⟨hA, hn⟩
  have hzero : P A = 0 := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hAnull
  exact (ne_of_gt hpos) hzero

end AhlbergHoffman.A2.PartB.Late
