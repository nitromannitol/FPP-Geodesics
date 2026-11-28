/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Measurable
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.PartB.LateAux.AssemblySetup

/-!
# The good-source event

The measurable event "the reference rays from `0` have at most `m` vertices outside a cone",
the cut event used to select a positive source event.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

/-- The vertices of `r` lying outside the cone `{x₀ ≥ κ |x₁|}` of the frame `A`. -/
def badSet (A : Plane ≃ₗᵢ[ℝ] Plane) (κ : ℝ) (r : ℕ → ℤ × ℤ) : Set ℕ :=
  {i | (A (toPlane (r i))) 0 < κ * |(A (toPlane (r i))) 1|}

/-- At most `m` vertices outside the cone. -/
def GoodCut (A : Plane ≃ₗᵢ[ℝ] Plane) (κ : ℝ) (m : ℕ) (r : ℕ → ℤ × ℤ) : Prop :=
  (badSet A κ r).Finite ∧ (badSet A κ r).ncard ≤ m

theorem goodCut_iff (A : Plane ≃ₗᵢ[ℝ] Plane) (κ : ℝ) (m : ℕ) (r : ℕ → ℤ × ℤ) :
    GoodCut A κ m r ↔ ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ badSet A κ r → s.card ≤ m := by
  constructor
  · rintro ⟨hfin, hcard⟩ s hs
    calc s.card = (↑s : Set ℕ).ncard := (Set.ncard_coe_finset s).symm
      _ ≤ (badSet A κ r).ncard := Set.ncard_le_ncard hs hfin
      _ ≤ m := hcard
  · intro h
    have hfin : (badSet A κ r).Finite := by
      by_contra hinf
      obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m + 1)
      have := h t ht
      omega
    refine ⟨hfin, ?_⟩
    have := h hfin.toFinset (by simp)
    rwa [← Set.ncard_eq_toFinset_card _ hfin] at this

theorem measurableSet_goodCut (A : Plane ≃ₗᵢ[ℝ] Plane) (κ : ℝ) (m : ℕ)
    {F : Config → ℕ → ℤ × ℤ} (hF : ∀ i, Measurable fun ω => F ω i) :
    MeasurableSet {ω | GoodCut A κ m (F ω)} := by
  have hM : ∀ i, MeasurableSet {ω | i ∈ badSet A κ (F ω)} := by
    intro i
    have h0 : Measurable fun ω => (A (toPlane (F ω i))) 0 :=
      (measurable_of_countable (fun z : ℤ × ℤ => (A (toPlane z)) 0)).comp (hF i)
    have h1 : Measurable fun ω => (A (toPlane (F ω i))) 1 :=
      (measurable_of_countable (fun z : ℤ × ℤ => (A (toPlane z)) 1)).comp (hF i)
    exact measurableSet_lt h0 (measurable_const.mul (continuous_abs.measurable.comp h1))
  have : {ω | GoodCut A κ m (F ω)} =
      ⋂ s : Finset ℕ, {ω | (∀ i ∈ s, i ∈ badSet A κ (F ω)) → s.card ≤ m} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, goodCut_iff]
    refine forall_congr' fun s => ?_
    constructor
    · intro h hs; exact h (fun i hi => hs i hi)
    · intro h hs; exact h (fun i hi => hs hi)
  rw [this]
  refine MeasurableSet.iInter fun s => ?_
  by_cases hs : s.card ≤ m
  · have : {ω | (∀ i ∈ s, i ∈ badSet A κ (F ω)) → s.card ≤ m} = univ := by
      ext ω; simp [hs]
    rw [this]; exact MeasurableSet.univ
  · have : {ω | (∀ i ∈ s, i ∈ badSet A κ (F ω)) → s.card ≤ m} =
        (⋂ i ∈ s, {ω | i ∈ badSet A κ (F ω)})ᶜ := by
      ext ω; simp [hs]
    rw [this]
    exact (Finset.measurableSet_biInter s fun i _ => hM i).compl

/-- The positive-probability event of the late-witness lemma: a class ray with the property from `0`, and
at most `m` vertices of both references outside the cone. -/
def sourceEvent (C Pr : Config → Set (ℕ → ℤ × ℤ)) (FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (A : Plane ≃ₗᵢ[ℝ] Plane) (κ : ℝ) (m : ℕ) : Set Config :=
  {ω | ∃ g ∈ C ω, g 0 = 0 ∧ g ∈ Pr ω} ∩
    {ω | GoodCut A κ m (FL ω 0)} ∩ {ω | GoodCut A κ m (FU ω 0)}

theorem nullMeasurableSet_sourceEvent (P : Measure Config) [IsProbabilityMeasure P]
    (C Pr : Config → Set (ℕ → ℤ × ℤ))
    (hCm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ C p.1})
    (hPm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ Pr p.1})
    {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hL : IsCoalescingFamily P FL)
    (hU : IsCoalescingFamily P FU) (A : Plane ≃ₗᵢ[ℝ] Plane) (κ : ℝ) (m : ℕ) :
    NullMeasurableSet (sourceEvent C Pr FL FU A κ m) P := by
  have hcoord : ∀ {F : Config → ℤ × ℤ → ℕ → ℤ × ℤ}, Measurable F →
      ∀ i, Measurable fun ω => F ω 0 i := by
    intro F hF i
    exact (measurable_pi_apply i).comp ((measurable_pi_apply 0).comp hF)
  exact ((nullMeasurableSet_has_class_property P C Pr hCm hPm 0).inter
    (measurableSet_goodCut A κ m (hcoord hL.1)).nullMeasurableSet).inter
    (measurableSet_goodCut A κ m (hcoord hU.1)).nullMeasurableSet

end AhlbergHoffman.A2.PartB.Late
