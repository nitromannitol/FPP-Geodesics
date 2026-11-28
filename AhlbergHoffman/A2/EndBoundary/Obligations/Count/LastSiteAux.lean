/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift

/-!
# Helper lemmas for `ae_no_last_site_of_stationary`

For a family `M : Config → Set ℤ` of sets of sites, the event `lastSiteEvent M i` says that `i` is the
largest element of `M ω` (Part IV, Section 5.3).

* `lastSiteEvent_nullMeasurableSet`: these events are null-measurable (a countable intersection);
* `lastSiteEvent_disjoint`: they are pairwise disjoint;
* `lastSiteEvent_measure_add`: for a stationary family they have equal probabilities
  (`P (lastSiteEvent M (i + k)) = P (lastSiteEvent M i)`);
* `lastSiteEvent_measure_eq_zero`: each of them has probability zero.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- The event that `i` is the last (largest) site of `M ω`. -/
@[expose] def lastSiteEvent (M : Config → Set ℤ) (i : ℤ) : Set Config :=
  {ω | i ∈ M ω ∧ ∀ j : ℤ, i < j → j ∉ M ω}

theorem lastSiteEvent_nullMeasurableSet (P : Measure Config) (M : Config → Set ℤ)
    (hM : ∀ i : ℤ, NullMeasurableSet {ω | i ∈ M ω} P) (i : ℤ) :
    NullMeasurableSet (lastSiteEvent M i) P := by
  have h : lastSiteEvent M i = {ω | i ∈ M ω} ∩ ⋂ j ∈ Ioi i, {ω | j ∈ M ω}ᶜ := by
    ext ω
    simp [lastSiteEvent]
  rw [h]
  exact (hM i).inter (NullMeasurableSet.biInter (Set.to_countable _) fun j _ => (hM j).compl)

theorem lastSiteEvent_disjoint (M : Config → Set ℤ) {i j : ℤ} (h : i < j) :
    Disjoint (lastSiteEvent M i) (lastSiteEvent M j) := by
  rw [Set.disjoint_left]
  rintro ω ⟨_, hi⟩ ⟨hj, _⟩
  exact hi j h hj

theorem lastSiteEvent_preimage_ae (P : Measure Config) (τ : ℤ × ℤ) (M : Config → Set ℤ) (k i : ℤ)
    (hk : ∀ᵐ ω ∂P, M (latticeShift (k • τ) ω) = (fun i : ℤ => i + k) ⁻¹' M ω) :
    latticeShift (k • τ) ⁻¹' lastSiteEvent M i =ᵐ[P] lastSiteEvent M (i + k) := by
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [hk] with ω hω
  simp only [mem_preimage, lastSiteEvent, mem_ofPred_eq, hω]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j hj => ?_⟩
    have := h2 (j - k) (by omega)
    simpa using this
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => h2 (j + k) (by omega)⟩

theorem lastSiteEvent_measure_add (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (τ : ℤ × ℤ) (M : Config → Set ℤ)
    (hM : ∀ i : ℤ, NullMeasurableSet {ω | i ∈ M ω} P)
    (hcov : ∀ k : ℤ, ∀ᵐ ω ∂P, M (latticeShift (k • τ) ω) = (fun i : ℤ => i + k) ⁻¹' M ω)
    (i k : ℤ) : P (lastSiteEvent M (i + k)) = P (lastSiteEvent M i) := by
  rw [← measure_congr (lastSiteEvent_preimage_ae P τ M k i (hcov k)),
    (hP.ergodic.1 (k • τ)).measure_preimage (lastSiteEvent_nullMeasurableSet P M hM i)]

theorem lastSiteEvent_measure_eq_zero (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (τ : ℤ × ℤ) (M : Config → Set ℤ)
    (hM : ∀ i : ℤ, NullMeasurableSet {ω | i ∈ M ω} P)
    (hcov : ∀ k : ℤ, ∀ᵐ ω ∂P, M (latticeShift (k • τ) ω) = (fun i : ℤ => i + k) ⁻¹' M ω)
    (i : ℤ) : P (lastSiteEvent M i) = 0 := by
  have heq : ∀ i : ℤ, P (lastSiteEvent M i) = P (lastSiteEvent M 0) := fun i => by
    simpa using lastSiteEvent_measure_add P hP τ M hM hcov 0 i
  have hsum : ∑' i : ℤ, P (lastSiteEvent M i) ≤ 1 := by
    rw [← measure_iUnion₀ (μ := P) (f := lastSiteEvent M) ?_
      (fun i => lastSiteEvent_nullMeasurableSet P M hM i)]
    · exact prob_le_one
    · intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact (lastSiteEvent_disjoint M h).aedisjoint
      · exact (lastSiteEvent_disjoint M h).symm.aedisjoint
  by_contra hne
  rw [heq i] at hne
  simp_rw [heq] at hsum
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (α := ℤ) hne] at hsum
  simp at hsum

theorem lastSiteEvent_ae_notMem (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (τ : ℤ × ℤ) (M : Config → Set ℤ)
    (hM : ∀ i : ℤ, NullMeasurableSet {ω | i ∈ M ω} P)
    (hcov : ∀ k : ℤ, ∀ᵐ ω ∂P, M (latticeShift (k • τ) ω) = (fun i : ℤ => i + k) ⁻¹' M ω) :
    ∀ᵐ ω ∂P, ∀ i : ℤ, ω ∉ lastSiteEvent M i := by
  rw [ae_all_iff]
  intro i
  exact measure_eq_zero_iff_ae_notMem.1 (lastSiteEvent_measure_eq_zero P hP τ M hM hcov i)

end AhlbergHoffman.A2.EndBoundary
