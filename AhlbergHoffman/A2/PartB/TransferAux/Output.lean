/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.OtherEdges
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Ignoring null exceptional outputs of a single-edge change

The deterministic metric-event lemmas need not hold at every possible new
weight (zero weights and ties can occur). For the all-values hypothesis in
the lowering conditional-expectation lemma, enlarge an output event by the
complement of a measurable full-probability good set. Its indicator has the
same conditional expectation. The resampling count then uses the original
output event and its path-length bound.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.Transfer

theorem exists_measurable_full_subset (P : Measure Config) {G : Set Config}
    (hG : ∀ᵐ ω ∂P, ω ∈ G) :
    ∃ G₀ : Set Config, MeasurableSet G₀ ∧ G₀ ⊆ G ∧ ∀ᵐ ω ∂P, ω ∈ G₀ := by
  obtain ⟨N, hN, hNm, hNnull⟩ := exists_measurable_superset_of_null (ae_iff.1 hG)
  refine ⟨Nᶜ, hNm.compl, ?_, ?_⟩
  · intro ω hω
    by_contra hnot
    exact hω (hN hnot)
  · apply ae_iff.2
    simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using hNnull

theorem condExp_indicator_union_compl_ae_eq (P : Measure Config) (e : Edge)
    {R G : Set Config} (hG : ∀ᵐ ω ∂P, ω ∈ G) :
    P[(R ∪ Gᶜ).indicator (fun _ => (1 : ℝ)) | otherEdges e] =ᵐ[P]
      P[R.indicator (fun _ => (1 : ℝ)) | otherEdges e] := by
  apply condExp_congr_ae
  filter_upwards [hG] with ω hω
  by_cases hR : ω ∈ R <;> simp only [Set.indicator, mem_union, mem_compl_iff, hR, hω,
    not_true_eq_false, or_false, ↓reduceIte]

end AhlbergHoffman.A2.PartB.Transfer
