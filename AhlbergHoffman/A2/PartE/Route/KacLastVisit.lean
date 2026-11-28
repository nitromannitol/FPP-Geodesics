/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Kac's bounds without an inverse: the last-visit argument

The map `T` only preserves `μ` (no inverse, `μ` not necessarily finite).

* `lintegral_sum_firstReturn_le_route`: for a measure-preserving `T`, the first return time `r` to a
  measurable set `U` and a measurable `g ≥ 0`, `∫_U ∑_{j<r} g(T^j x) dμ ≤ ∫ g dμ`;
* `lintegral_firstReturn_le_route`: Kac's bound `∫_U r dμ ≤ μ(X)`.

The argument is the last-visit argument: with `A_j = {x ∈ U : j < r x}` the sets `T^{-(N-j)}(A_j ∩ T^{-j} B)`,
`0 ≤ j ≤ N`, are pairwise disjoint subsets of `T^{-N} B`, so `∑_j μ(A_j ∩ T^{-j} B) ≤ μ B`, that is
`∑_j (T^j)_*(μ|_{A_j}) ≤ μ`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartE

/-- The `j`-th level `{x ∈ U : j < r x}` of the excursions over `U` is measurable. -/
private theorem kacLV_measurableSet_level {X : Type*} [MeasurableSpace X] {U : Set X}
    (hU : MeasurableSet U) {r : X → ℕ} (hr : Measurable r) (j : ℕ) :
    MeasurableSet (U ∩ {x | j < r x}) :=
  hU.inter (measurableSet_lt measurable_const hr)

/-- The sets `T^{-(N-j)}(A_j ∩ T^{-j} B)` and `T^{-(N-j')}(A_{j'} ∩ T^{-j'} B)` are disjoint for `j < j' ≤ N`:
a common point `y` has `x = T^{N-j'} y ∈ U` with `j' < r x`, and `T^{j'-j} x = T^{N-j} y ∈ U`, against the
minimality of the first return time `r x`. -/
private theorem kacLV_disjoint_levels {X : Type*} {T : X → X} {U : Set X} {r : X → ℕ}
    (hfirst : ∀ x ∈ U, 1 ≤ r x ∧ T^[r x] x ∈ U ∧ ∀ j, 1 ≤ j → j < r x → T^[j] x ∉ U)
    {B : Set X} {N j j' : ℕ} (hjj' : j < j') (hj' : j' ≤ N) :
    Disjoint (T^[N - j] ⁻¹' ((U ∩ {x | j < r x}) ∩ T^[j] ⁻¹' B))
      (T^[N - j'] ⁻¹' ((U ∩ {x | j' < r x}) ∩ T^[j'] ⁻¹' B)) := by
  rw [Set.disjoint_left]
  intro y hy hy'
  have hx : T^[N - j'] y ∈ U := hy'.1.1
  have hlt : j' < r (T^[N - j'] y) := hy'.1.2
  have hxU : T^[j' - j] (T^[N - j'] y) ∈ U := by
    have h : T^[j' - j] (T^[N - j'] y) = T^[N - j] y := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    rw [h]
    exact hy.1.1
  exact (hfirst _ hx).2.2 (j' - j) (by omega) (by omega) hxU

/-- The key inequality: `∑_j μ(A_j ∩ T^{-j} B) ≤ μ B` for a measurable `B`. -/
private theorem kacLV_tsum_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {U : Set X} (hU : MeasurableSet U) {r : X → ℕ}
    (hr : Measurable r)
    (hfirst : ∀ x ∈ U, 1 ≤ r x ∧ T^[r x] x ∈ U ∧ ∀ j, 1 ≤ j → j < r x → T^[j] x ∉ U)
    {B : Set X} (hB : MeasurableSet B) :
    ∑' j, μ ((U ∩ {x | j < r x}) ∩ T^[j] ⁻¹' B) ≤ μ B := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  set E : ℕ → Set X := fun j => T^[N - j] ⁻¹' ((U ∩ {x | j < r x}) ∩ T^[j] ⁻¹' B) with hE
  have hEmeas : ∀ j, MeasurableSet (E j) := fun j =>
    (hT.measurable.iterate (N - j)) (((kacLV_measurableSet_level hU hr j).inter
      ((hT.measurable.iterate j) hB)))
  have hEmeasure : ∀ j, μ (E j) = μ ((U ∩ {x | j < r x}) ∩ T^[j] ⁻¹' B) := fun j =>
    (hT.iterate (N - j)).measure_preimage
      (((kacLV_measurableSet_level hU hr j).inter ((hT.measurable.iterate j) hB)).nullMeasurableSet)
  have hdisj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint E := by
    intro j hj j' hj' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact kacLV_disjoint_levels hfirst h (by simp at hj'; omega)
    · exact (kacLV_disjoint_levels hfirst h (by simp at hj; omega)).symm
  have hsub : (⋃ j ∈ Finset.range N, E j) ⊆ T^[N] ⁻¹' B := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨j, hj, hyj⟩ := hy
    have hjN : j ≤ N := by simp at hj; omega
    have h1 : T^[j] (T^[N - j] y) ∈ B := hyj.2
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hjN] at h1
    exact h1
  calc ∑ j ∈ Finset.range N, μ ((U ∩ {x | j < r x}) ∩ T^[j] ⁻¹' B)
      = ∑ j ∈ Finset.range N, μ (E j) := Finset.sum_congr rfl fun j _ => (hEmeasure j).symm
    _ = μ (⋃ j ∈ Finset.range N, E j) := (measure_biUnion_finset hdisj fun j _ => hEmeas j).symm
    _ ≤ μ (T^[N] ⁻¹' B) := measure_mono hsub
    _ = μ B := (hT.iterate N).measure_preimage hB.nullMeasurableSet

/-- The sum of the push-forwards `(T^j)_*(μ|_{A_j})` of the restrictions to the levels `A_j = {x ∈ U : j < r x}`
is at most `μ`. -/
private theorem kacLV_measure_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {U : Set X} (hU : MeasurableSet U) {r : X → ℕ}
    (hr : Measurable r)
    (hfirst : ∀ x ∈ U, 1 ≤ r x ∧ T^[r x] x ∈ U ∧ ∀ j, 1 ≤ j → j < r x → T^[j] x ∉ U) :
    Measure.sum (fun j : ℕ => (μ.restrict (U ∩ {x | j < r x})).map T^[j]) ≤ μ := by
  rw [Measure.le_iff]
  intro B hB
  rw [Measure.sum_apply _ hB]
  have h : ∀ j : ℕ, (μ.restrict (U ∩ {x | j < r x})).map T^[j] B =
      μ ((U ∩ {x | j < r x}) ∩ T^[j] ⁻¹' B) := fun j => by
    rw [Measure.map_apply (hT.measurable.iterate j) hB,
      Measure.restrict_apply ((hT.measurable.iterate j) hB), Set.inter_comm]
  simp only [h]
  exact kacLV_tsum_le hT hU hr hfirst hB

/-- On `U`, the finite sum over the excursion is the sum over all `j` of the indicators of the levels. -/
private theorem kacLV_sum_eq_tsum {X : Type*} {T : X → X} {U : Set X} {r : X → ℕ} {g : X → ℝ≥0∞}
    {x : X} (hx : x ∈ U) :
    ∑ j ∈ Finset.range (r x), g (T^[j] x) =
      ∑' j : ℕ, (U ∩ {x | j < r x}).indicator (fun y => g (T^[j] y)) x := by
  rw [tsum_eq_sum (s := Finset.range (r x))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Set.indicator_of_mem]
    exact ⟨hx, by simpa using hj⟩
  · intro j hj
    rw [Set.indicator_of_notMem]
    intro hmem
    exact hj (by simpa using hmem.2)

/-- **The weighted Kac inequality.** Let `T` preserve `μ`
and `r` be the first return time to a measurable set `U` (on `U`). Then for every measurable `g ≥ 0`,
`∫_U ∑_{j<r(x)} g(T^j x) dμ ≤ ∫ g dμ`. No inverse of `T` is needed. The argument (the proof of Kac's bound with the weight
`g`): with `A_j = {x ∈ U : r(x) > j}`, `∫_U ∑_{j<r} g(T^j x) dμ = ∑_j ∫ g d(T^j)_*(μ|_{A_j})`, and
`∑_j (T^j)_*(μ|_{A_j}) ≤ μ`: for a measurable `B` and `N ∈ ℕ` the sets `T^{-(N-j)}(A_j ∩ T^{-j} B)`, `0 ≤ j ≤ N`, are
pairwise disjoint subsets of `T^{-N} B` (last visit to `U` before time `N` at time `N - j`) of measures
`μ(A_j ∩ T^{-j} B)`. (For an invertible `T` these are the disjoint excursion towers `T^j(A_j)`.) -/
theorem lintegral_sum_firstReturn_le_route {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {U : Set X} (hU : MeasurableSet U) {r : X → ℕ} (hr : Measurable r)
    (hfirst : ∀ x ∈ U, 1 ≤ r x ∧ T^[r x] x ∈ U ∧ ∀ j, 1 ≤ j → j < r x → T^[j] x ∉ U)
    {g : X → ENNReal} (hg : Measurable g) :
    ∫⁻ x in U, ∑ j ∈ Finset.range (r x), g (T^[j] x) ∂μ ≤ ∫⁻ x, g x ∂μ := by
  have hlevel := kacLV_measurableSet_level hU hr
  have h1 : ∫⁻ x in U, ∑ j ∈ Finset.range (r x), g (T^[j] x) ∂μ =
      ∫⁻ x in U, ∑' j : ℕ, (U ∩ {x | j < r x}).indicator (fun y => g (T^[j] y)) x ∂μ :=
    setLIntegral_congr_fun hU fun x hx => kacLV_sum_eq_tsum hx
  have h2 : ∫⁻ x in U, ∑' j : ℕ, (U ∩ {x | j < r x}).indicator (fun y => g (T^[j] y)) x ∂μ =
      ∑' j : ℕ, ∫⁻ x, g x ∂((μ.restrict (U ∩ {x | j < r x})).map T^[j]) := by
    rw [lintegral_tsum (f := fun (j : ℕ) (x : X) =>
        (U ∩ {x | j < r x}).indicator (fun y => g (T^[j] y)) x) fun j =>
      ((hg.comp (hT.measurable.iterate j)).indicator (hlevel j)).aemeasurable]
    refine tsum_congr fun j => ?_
    rw [lintegral_indicator (hlevel j), Measure.restrict_restrict_of_subset Set.inter_subset_left,
      lintegral_map hg (hT.measurable.iterate j)]
  rw [h1, h2, ← lintegral_sum_measure]
  exact lintegral_mono' (kacLV_measure_le hT hU hr hfirst) le_rfl

/-- **Kac's bound.** If `T` preserves `μ` and `r` is the first return time to a measurable set `U` (on `U`), then
`∫_U r dμ ≤ μ(X)`. No inverse of `T` is needed. The argument (last visits): put `A_j = {x ∈ U : r(x) > j}`; for
`N ∈ ℕ` the sets `T^{-(N-j)} A_j`, `0 ≤ j ≤ N`, are pairwise disjoint (a point of the `j`-th set has its last visit to
`U` among the times `0, …, N` at time `N - j`) and `μ(T^{-(N-j)} A_j) = μ(A_j)`, so `∑_{j ≤ N} μ(A_j) ≤ μ(X)`; and
`∫_U r dμ = ∑_j μ(A_j)`. (For an invertible `T` these are the disjoint excursion towers
`{T^j x : x ∈ U, 0 ≤ j < r(x)}`.) -/
theorem lintegral_firstReturn_le_route {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {U : Set X} (hU : MeasurableSet U) {r : X → ℕ} (hr : Measurable r)
    (hfirst : ∀ x ∈ U, 1 ≤ r x ∧ T^[r x] x ∈ U ∧ ∀ j, 1 ≤ j → j < r x → T^[j] x ∉ U) :
    ∫⁻ x in U, (r x : ℝ≥0∞) ∂μ ≤ μ univ := by
  have h := lintegral_sum_firstReturn_le_route hT hU hr hfirst (g := fun _ => 1) measurable_const
  simpa using h

end AhlbergHoffman.A2.PartE
