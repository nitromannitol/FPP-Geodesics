/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Coding_EntryLookup

/-! # Eligible vertex occurrences as a predicate of the finite record

A strict inspection buffer
puts every eligible vertex at fraction zero of its retained occurrence.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.P1

def recordEligible (A B : ℝ) (xs : List RoadEntry) (i : ℤ) : Prop :=
  0 ≤ i ∧ i.toNat < xs.length ∧ (recordEntry xs i.toNat).2.1.1 = 0 ∧
    A ≤ (recordEntry xs i.toNat).2.2 0 ∧ (recordEntry xs i.toNat).2.2 0 ≤ B

theorem record_vertex_eq (R : ParametrizedWalk) {a b : ℝ} (hab : a < b)
    {A B : ℝ} (i : ℤ) (hi : recordEligible A B (roadRecord R a b hab.le).2 i) :
    (recordEntry (roadRecord R a b hab.le).2 i.toNat).1.1 =
      R.1.1 (i+⌊cutParameter R a⌋) := by
  have hk := hi.2.1
  rw [roadRecord_length R hab] at hk
  rw [recordEntry_roadRecord R hab _ hk]
  change R.1.1 (⌊cutParameter R a⌋+(i.toNat : ℤ)) = R.1.1 (i+⌊cutParameter R a⌋)
  rw [Int.toNat_of_nonneg hi.1,add_comm]

theorem recordEligible_road_iff (R : ParametrizedWalk) {a b A B : ℝ}
    (hab : a < b) (ha : a < A) (hb : B < b) (i : ℤ) :
    recordEligible A B (roadRecord R a b hab.le).2 i ↔
      A ≤ R.1.2 ((i+⌊cutParameter R a⌋ : ℤ) : ℝ) ∧
        R.1.2 ((i+⌊cutParameter R a⌋ : ℤ) : ℝ) ≤ B := by
  let l := cutParameter R a
  let r := lastParameter R b
  constructor
  · intro hi
    have hk := hi.2.1
    rw [roadRecord_length R hab] at hk
    have he := recordEntry_roadRecord R hab i.toNat hk
    have hz := hi.2.2.1
    rw [he] at hz
    have hc := occurrenceEntry_start R l r i.toNat hz
    have hindex : occurrenceIndex (R,l,r) i.toNat = i+⌊l⌋ := by
      dsimp only [occurrenceIndex]
      have hcast := Int.toNat_of_nonneg hi.1
      omega
    rw [hindex] at hc
    have h₀ := hi.2.2.2.1
    have h₁ := hi.2.2.2.2
    rw [he,hc] at h₀ h₁
    exact ⟨h₀,h₁⟩
  · intro hi
    obtain ⟨k,hk,hindex,hu⟩ := interior_occurrence_index R hab (i+⌊l⌋)
      (ha.trans_le hi.1) (hi.2.trans_lt hb)
    have hki : (k : ℤ) = i := by change ⌊l⌋+(k : ℤ) = i+⌊l⌋ at hindex; omega
    have hi0 : 0 ≤ i := by omega
    have hki' : k = i.toNat := by omega
    subst k
    have he := recordEntry_roadRecord R hab i.toNat hk
    have hz : (occurrenceEntry (R,l,r) i.toNat).2.1.1 = 0 := by
      change occurrenceLeft _ _-occurrenceIndex _ _ = 0
      rw [hu,hindex,sub_self]
    have hc := occurrenceEntry_start R l r i.toNat hz
    rw [hindex] at hc
    refine ⟨hi0,?_,?_,?_,?_⟩
    · rw [roadRecord_length R hab]; exact hk
    · rw [he]; exact hz
    · rw [he,hc]; exact hi.1
    · rw [he,hc]; exact hi.2

end AhlbergHoffman.Strict.R415.P1
