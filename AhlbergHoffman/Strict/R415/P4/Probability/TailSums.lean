/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.ThinEvents
public import AhlbergHoffman.Strict.R415.P4.Probability.Collisions
import Mathlib.Tactic

/-! # Multiplicity and collision charges for strict tail sums -/

public noncomputable section

open MeasureTheory Set Finset
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

/-- The multiplicity factor is explicit, including the case of empty lists. -/
theorem list_sum_le_multiplicity {ι : Type*} [DecidableEq ι]
    (l : List ι) (f : ι → ℝ≥0) (m : ℕ) (hm : ∀ z, l.count z ≤ m) :
    (l.map f).sum ≤ (m : ℝ≥0)*∑ z ∈ l.toFinset, f z := by
  rw [Finset.sum_list_map_count]
  calc
    _ ≤ (∑ z ∈ l.toFinset, (m : ℝ≥0)*f z) := by
      apply Finset.sum_le_sum
      intro z _
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hm z)) (zero_le (a := f z))
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- At a selected large site, its collision value is either zero or the
same selected large value. This is valid at atoms and for threshold zero. -/
theorem collisionValue_eq_tail_of_lt {Ω ι : Type*} (Y : ι → Ω → ℝ≥0)
    (N : ι → Finset ι) {T : ℝ} (hT : 0 ≤ T) (z : ι) (ω : Ω)
    (hz : T < (Y z ω : ℝ)) :
    collisionValue Y N z ω = tailValue (collisionValue Y N) T z ω := by
  classical
  by_cases h : ∃ w ∈ N z, Y z ω ≤ Y w ω
  · simp only [tailValue,collisionValue,ite_eq_left h,ite_eq_left hz]
  · simp only [tailValue,collisionValue,ite_eq_right h,NNReal.coe_zero,
      not_lt_of_ge hT,ite_false]

/-- One retained set and one collision charge suffice for every finite
selected set. The retained set may depend on all the observations. -/
theorem prune_tail_finset {Ω ι : Type*} [DecidableEq ι]
    (Y : ι → Ω → ℝ≥0) (N : ι → Finset ι)
    (hN : ∀ z w, w ∈ N z → z ∈ N w) (A : Finset ι)
    {T : ℝ} (hT : 0 ≤ T) (ω : Ω) :
    ∃ K ⊆ A, (K : Set ι).Pairwise (fun z w => w ∉ N z) ∧
      (∑ z ∈ A, tailValue Y T z ω) ≤
        (∑ z ∈ K, Y z ω)+∑ z ∈ A, tailValue (collisionValue Y N) T z ω := by
  classical
  let S := A.filter (fun z => T < (Y z ω : ℝ))
  obtain ⟨K,hK,hsep,hbound⟩ := collision_pruning Y N hN S ω
  refine ⟨K,hK.trans (Finset.filter_subset _ _),hsep,?_⟩
  have hsum : (∑ z ∈ A, tailValue Y T z ω) = ∑ z ∈ S, Y z ω := by
    rw [Finset.sum_filter]
    rfl
  rw [hsum]
  apply hbound.trans (add_le_add le_rfl ?_)
  calc (∑ z ∈ S, collisionValue Y N z ω) =
      ∑ z ∈ S, tailValue (collisionValue Y N) T z ω := by
        apply Finset.sum_congr rfl
        intro z hz
        exact collisionValue_eq_tail_of_lt Y N hT z ω (Finset.mem_filter.1 hz).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => zero_le)

/-- Any subset covered by an admissible visiting list is charged to the
same supremum, regardless of the order of selection. -/
theorem tail_sum_le_admissibleMaximum {Ω ι : Type*} [DecidableEq ι]
    (Y : ι → Ω → ℝ≥0) (P : List ι → Prop) (T : ℝ) (ω : Ω)
    (tour : List ι) (htour : P tour) (A : Finset ι) (hA : A ⊆ tour.toFinset) :
    ((∑ z ∈ A, tailValue Y T z ω : ℝ≥0) : ℝ≥0∞) ≤ admissibleTailMaximum Y P T ω := by
  classical
  have hsum : (tour.dedup.map (fun z => if T < (Y z ω : ℝ) then (Y z ω : ℝ≥0∞) else 0)).sum =
      ∑ z ∈ tour.toFinset, (tailValue Y T z ω : ℝ≥0∞) := by
    have heq (z : ι) : (tailValue Y T z ω : ℝ≥0∞) =
        if T < (Y z ω : ℝ) then (Y z ω : ℝ≥0∞) else 0 := by
      unfold tailValue; split_ifs <;> rfl
    simp_rw [← heq]
    rw [← List.sum_toFinset _ (List.nodup_dedup tour),List.toFinset_dedup]
  have hb : (∑ z ∈ tour.toFinset, (tailValue Y T z ω : ℝ≥0∞)) ≤
      admissibleTailMaximum Y P T ω := by
    unfold admissibleTailMaximum
    apply le_iSup_of_le tour
    rw [ite_eq_left htour,hsum]
  apply le_trans ?_ hb
  rw [ENNReal.ofNNReal_finsetSum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => zero_le)

end AhlbergHoffman.Strict.R415.P4
