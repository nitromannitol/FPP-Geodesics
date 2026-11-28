/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Helpers for the exposure estimate: first occurrence and independence

Source: Part I, Section 5 and (5.1) (the first level admitting a witness decides using
only bonds at or below that level).

* `ExposureAux.firstSet`: the part of `W v` not covered by the `W u` with `u` strictly before `v` for a key, a
  partition of `⋃ W v` into pieces `firstSet v`, one per index (`pairwiseDisjoint_firstSet`, `iUnion_firstSet`);
* `ExposureAux.measurableSet_firstSet`: the piece of `v` is measurable for the σ-algebra of `v` when the σ-algebras of
  earlier indices are contained in it;
* `ExposureAux.exists_levelKey`: an injective key on sites, in the lexicographic order of level and a code, which
  refines the level;
* `ExposureAux.mul_measure_le_measure_inter`: for i.i.d. weights and events on disjoint sets of bonds,
  `p ≤ P B` gives `p P(A) ≤ P(A ∩ B)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.ExposureAux

/-! ### The first occurrence -/

/-- The part of `W v` not covered by the `W u` with `u ∈ V` strictly before `v` for the key. -/
def firstSet {ι Ω α : Type*} [LinearOrder α] (key : ι → α) (V : Finset ι) (W : ι → Set Ω) (v : ι) :
    Set Ω :=
  W v \ ⋃ u ∈ V.filter (fun u ↦ key u < key v), W u

section FirstSet

variable {ι Ω α : Type*} [LinearOrder α] {key : ι → α} {V : Finset ι} {W : ι → Set Ω}

theorem mem_firstSet {v : ι} {x : Ω} :
    x ∈ firstSet key V W v ↔ x ∈ W v ∧ ∀ u ∈ V, key u < key v → x ∉ W u := by
  simp only [firstSet, mem_sdiff, mem_iUnion, Finset.mem_filter, exists_prop, not_exists, not_and]
  exact and_congr_right fun _ ↦ ⟨fun h u hu hlt ↦ h u ⟨hu, hlt⟩, fun h u hu ↦ h u hu.1 hu.2⟩

theorem firstSet_subset (v : ι) : firstSet key V W v ⊆ W v :=
  sdiff_subset

/-- The pieces `firstSet v`, `v ∈ V`, are pairwise disjoint when the key is injective on `V`. -/
theorem pairwiseDisjoint_firstSet (hkey : Set.InjOn key V) :
    (V : Set ι).PairwiseDisjoint (firstSet key V W) := by
  intro u hu v hv huv
  rw [Function.onFun, Set.disjoint_left]
  intro x hxu hxv
  rw [mem_firstSet] at hxu hxv
  rcases lt_or_gt_of_ne (fun h ↦ huv (hkey hu hv h)) with h | h
  · exact hxv.2 u hu h hxu.1
  · exact hxu.2 v hv h hxv.1

/-- The pieces `firstSet v`, `v ∈ V`, have the same union as the sets `W v`, `v ∈ V`. -/
theorem iUnion_firstSet : ⋃ v ∈ V, firstSet key V W v = ⋃ v ∈ V, W v := by
  refine subset_antisymm (iUnion₂_mono fun v _ ↦ firstSet_subset v) ?_
  intro x hx
  simp only [mem_iUnion, exists_prop] at hx ⊢
  obtain ⟨v, hv, hxv⟩ := hx
  classical
  obtain ⟨m, hm, hmin⟩ := (V.filter (fun u ↦ x ∈ W u)).exists_min_image key
    ⟨v, Finset.mem_filter.2 ⟨hv, hxv⟩⟩
  rw [Finset.mem_filter] at hm
  refine ⟨m, hm.1, mem_firstSet.2 ⟨hm.2, fun u hu hlt hxu ↦ ?_⟩⟩
  exact absurd (hmin u (Finset.mem_filter.2 ⟨hu, hxu⟩)) (not_le.2 hlt)

/-- The piece of `v` is measurable for the σ-algebra of `v` when the sets of the indices before `v` are measurable for
σ-algebras contained in it. -/
theorem measurableSet_firstSet {m : ι → MeasurableSpace Ω} {v : ι} (hv : v ∈ V)
    (hW : ∀ u ∈ V, MeasurableSet[m u] (W u)) (hm : ∀ u ∈ V, key u < key v → m u ≤ m v) :
    MeasurableSet[m v] (firstSet key V W v) := by
  refine (hW v hv).diff (Finset.measurableSet_biUnion _ fun u hu ↦ ?_)
  rw [Finset.mem_filter] at hu
  exact hm u hu.1 hu.2 _ (hW u hu.1)

end FirstSet

/-! ### A key refining the level -/

/-- An injective key on sites, in the lexicographic order of the level and a code of the site, which refines the
level: a smaller key has level at most the level. -/
theorem exists_levelKey (Φ : ℤ × ℤ → ℝ) :
    ∃ key : ℤ × ℤ → ℝ ×ₗ ℕ, Function.Injective key ∧ ∀ u v, key u < key v → Φ u ≤ Φ v := by
  refine ⟨fun v ↦ toLex (Φ v, Encodable.encode v), fun u v h ↦ ?_, fun u v h ↦ ?_⟩
  · have h' := toLex.injective h
    exact Encodable.encode_injective (Prod.mk.inj h').2
  · rw [Prod.Lex.toLex_lt_toLex] at h
    rcases h with h | h
    · exact h.le
    · exact h.1.le

/-! ### Independence of events on disjoint sets of bonds -/

/-- For i.i.d. weights and events `A`, `B` on disjoint sets of bonds, `p ≤ P B` gives `p P(A) ≤ P(A ∩ B)`. -/
theorem mul_measure_le_measure_inter {P : Measure Config} {F : Measure ℝ≥0} (hP : IsIIDWeights P F)
    {S T : Set Edge} (hST : Disjoint S T) {A B : Set Config}
    (hA : MeasurableSet[cylinderEvents S] A) (hB : MeasurableSet[cylinderEvents T] B) {p : ℝ≥0∞}
    (hp : p ≤ P B) : p * P A ≤ P (A ∩ B) := by
  rw [(Indep_iff _ _ P).1 (Shape.indep_cylinderEvents hP hST) _ _ hA hB, mul_comm p]
  exact mul_le_mul_right hp _

end AhlbergHoffman.Ordinary.ExposureAux
