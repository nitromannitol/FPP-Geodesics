/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.FirstReturn.Basic
public import AhlbergHoffman.Infra.Ergodic.Birkhoff
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# First return maps: measure facts

For an invertible measure-preserving map `T` of a finite measure space and a measurable set `U`
(for the induced Atkinson recurrence and the proof that the corner end intervals are empty):

* two-sided Poincaré recurrence: `μ (U \ biRecurrentSet T U) = 0`;
* the induced map `inducedEquiv T hU` preserves `μ.restrict U`;
* the tower bound `∫_U ∑_{j < r_U} g ∘ T^j dμ ≤ ∫ g dμ` and Kac's bound `∫_U r_U dμ ≤ μ(X)`;
* integrability of `r_U` and of the Birkhoff sums over one return;
* the almost sure convergence of `n_k / k` on `U` (Birkhoff for the induced map).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartE

variable {α : Type*} [MeasurableSpace α]

/-! ### Two-sided Poincaré recurrence -/

theorem measure_diff_biRecurrentSet {μ : Measure α} [IsFiniteMeasure μ] {T : α ≃ᵐ α}
    (hT : MeasurePreserving T μ μ) {U : Set α} (hU : MeasurableSet U) :
    μ (U \ biRecurrentSet T U) = 0 := by
  have h1 := hT.conservative.ae_mem_imp_frequently_image_mem hU.nullMeasurableSet
  have h2 := (MeasurePreserving.symm T hT).conservative.ae_mem_imp_frequently_image_mem
    hU.nullMeasurableSet
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h1, h2] with x hx1 hx2 hxU
  exact hxU.2 ⟨hxU.1, hx1 hxU.1, hx2 hxU.1⟩

private theorem restrict_eq_restrict_biRecurrentSet {μ : Measure α} [IsFiniteMeasure μ]
    {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) {U : Set α} (hU : MeasurableSet U) :
    μ.restrict U = μ.restrict (biRecurrentSet T U) := by
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨measure_diff_biRecurrentSet hT hU, ?_⟩)
  rw [sdiff_eq_empty.2 (biRecurrentSet_subset T U)]
  exact measure_empty

private theorem ae_restrict_mem_biRecurrentSet {μ : Measure α} [IsFiniteMeasure μ]
    {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) {U : Set α} (hU : MeasurableSet U) :
    ∀ᵐ x ∂(μ.restrict U), x ∈ biRecurrentSet T U := by
  rw [restrict_eq_restrict_biRecurrentSet hT hU]
  exact ae_restrict_mem (measurableSet_biRecurrentSet T hU)

/-! ### The induced map preserves the restricted measure -/

private theorem image_iterate_eq_preimage_symm_iterate (T : α ≃ᵐ α) (n : ℕ) (S : Set α) :
    T^[n] '' S = T.symm^[n] ⁻¹' S :=
  congrFun (Set.image_eq_preimage_of_inverse (firstReturn_symm_iterate_iterate_self T n)
    (firstReturn_iterate_symm_iterate_self T n)) S

private theorem measurableSet_image_iterate (T : α ≃ᵐ α) (n : ℕ) {S : Set α}
    (hS : MeasurableSet S) : MeasurableSet (T^[n] '' S) := by
  rw [image_iterate_eq_preimage_symm_iterate]
  exact (T.symm.measurable.iterate n) hS

private theorem measure_image_iterate {μ : Measure α} {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ)
    (n : ℕ) {S : Set α} (hS : MeasurableSet S) : μ (T^[n] '' S) = μ S := by
  rw [image_iterate_eq_preimage_symm_iterate]
  exact ((MeasurePreserving.symm T hT).iterate n).measure_preimage hS.nullMeasurableSet

/-- The induced map preserves the measure of every measurable subset of the recurrent part. -/
private theorem measure_image_inducedEquiv {μ : Measure α} {T : α ≃ᵐ α}
    (hT : MeasurePreserving T μ μ) {U : Set α} (hU : MeasurableSet U) {S : Set α}
    (hS : MeasurableSet S) (hSU : S ⊆ biRecurrentSet T U) :
    μ (inducedEquiv T hU '' S) = μ S := by
  have hr : Measurable (firstReturnTime T U) := measurable_firstReturnTime T.measurable hU
  set P : ℕ → Set α := fun n => S ∩ {x | firstReturnTime T U x = n} with hP
  have hPm : ∀ n, MeasurableSet (P n) := fun n =>
    hS.inter (hr (measurableSet_singleton n))
  have hSP : S = ⋃ n, P n := by
    ext x
    simp [hP]
  have himg : inducedEquiv T hU '' S = ⋃ n, T^[n] '' P n := by
    ext y
    constructor
    · rintro ⟨x, hxS, rfl⟩
      refine mem_iUnion.2 ⟨firstReturnTime T U x, x, ⟨hxS, rfl⟩, ?_⟩
      rw [inducedEquiv_apply_of_mem T hU (hSU hxS)]
      rfl
    · intro hy
      obtain ⟨n, x, ⟨hxS, hxn⟩, rfl⟩ := mem_iUnion.1 hy
      refine ⟨x, hxS, ?_⟩
      rw [inducedEquiv_apply_of_mem T hU (hSU hxS)]
      have : firstReturnTime T U x = n := hxn
      rw [firstReturnMap, this]
  have hdisj : Pairwise (Function.onFun Disjoint fun n => T^[n] '' P n) := by
    intro n m hnm
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨x, ⟨hxS, hxn⟩, rfl⟩ ⟨x', ⟨hx'S, hx'm⟩, hxx'⟩
    have h1 : inducedEquiv T hU x = T^[n] x := by
      rw [inducedEquiv_apply_of_mem T hU (hSU hxS), firstReturnMap]
      have : firstReturnTime T U x = n := hxn
      rw [this]
    have h2 : inducedEquiv T hU x' = T^[m] x' := by
      rw [inducedEquiv_apply_of_mem T hU (hSU hx'S), firstReturnMap]
      have : firstReturnTime T U x' = m := hx'm
      rw [this]
    have hxe : x' = x := (inducedEquiv T hU).injective (by rw [h1, h2, hxx'])
    subst hxe
    exact hnm ((show firstReturnTime T U x' = n from hxn).symm.trans
      (show firstReturnTime T U x' = m from hx'm))
  rw [himg, measure_iUnion hdisj fun n => measurableSet_image_iterate T n (hPm n)]
  conv_rhs => rw [hSP]
  rw [measure_iUnion (fun n m hnm => ?_) hPm]
  · exact tsum_congr fun n => measure_image_iterate hT n (hPm n)
  · rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨-, hxn⟩ ⟨-, hxm⟩
    exact hnm (hxn.symm.trans hxm)

theorem measurePreserving_inducedEquiv {μ : Measure α} [IsFiniteMeasure μ] {T : α ≃ᵐ α}
    (hT : MeasurePreserving T μ μ) {U : Set α} (hU : MeasurableSet U) :
    MeasurePreserving (inducedEquiv T hU) (μ.restrict U) (μ.restrict U) := by
  rw [restrict_eq_restrict_biRecurrentSet hT hU]
  have hUm : MeasurableSet (biRecurrentSet T U) := measurableSet_biRecurrentSet T hU
  refine ⟨(inducedEquiv T hU).measurable, ?_⟩
  ext A hA
  have hAm : MeasurableSet (inducedEquiv T hU ⁻¹' A) := (inducedEquiv T hU).measurable hA
  rw [Measure.map_apply (inducedEquiv T hU).measurable hA, Measure.restrict_apply hAm,
    Measure.restrict_apply hA]
  have himgU : inducedEquiv T hU '' biRecurrentSet T U = biRecurrentSet T U := by
    refine Set.Subset.antisymm (image_subset_iff.2 (mapsTo_inducedEquiv T hU)) fun y hy => ?_
    refine ⟨(inducedEquiv T hU).symm y, ?_, (inducedEquiv T hU).apply_symm_apply y⟩
    rw [inducedEquiv_symm_apply_of_mem T hU hy, ← biRecurrentSet_symm]
    exact firstReturnMap_mem_biRecurrentSet (by rw [biRecurrentSet_symm]; exact hy)
  have hS : inducedEquiv T hU '' (inducedEquiv T hU ⁻¹' A ∩ biRecurrentSet T U) =
      A ∩ biRecurrentSet T U := by
    rw [inter_comm, image_inter_preimage, himgU, inter_comm]
  rw [← measure_image_inducedEquiv hT hU (hAm.inter hUm) inter_subset_right, hS]

/-! ### The tower bound and Kac's bound -/

/-- The levels `T^[j] '' (U' ∩ {j < r})` of the tower over the recurrent part are disjoint. -/
private theorem disjoint_tower_levels {T : α ≃ᵐ α} {U : Set α} {j k : ℕ} (hjk : j < k) :
    Disjoint (T.symm^[j] ⁻¹' (biRecurrentSet T U ∩ {x | j < firstReturnTime T U x}))
      (T.symm^[k] ⁻¹' (biRecurrentSet T U ∩ {x | k < firstReturnTime T U x})) := by
  rw [Set.disjoint_left]
  intro x hxj hxk
  have ha : T.symm^[j] x ∈ biRecurrentSet T U := hxj.1
  have hb : T.symm^[k] x ∈ biRecurrentSet T U := hxk.1
  have hbr : k < firstReturnTime T U (T.symm^[k] x) := hxk.2
  have hba : T.symm^[k] x = T.symm^[k - j] (T.symm^[j] x) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjk.le]
  have hab : T^[k - j] (T.symm^[k] x) = T.symm^[j] x := by
    rw [hba, firstReturn_iterate_symm_iterate_self]
  exact iterate_notMem_of_lt_firstReturnTime (by omega) (by omega)
    (hab ▸ biRecurrentSet_subset T U ha)

theorem lintegral_sum_range_firstReturnTime_le {μ : Measure α} [IsFiniteMeasure μ] {T : α ≃ᵐ α}
    (hT : MeasurePreserving T μ μ) {U : Set α} (hU : MeasurableSet U) {g : α → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x in U, ∑ j ∈ Finset.range (firstReturnTime T U x), g (T^[j] x) ∂μ ≤ ∫⁻ x, g x ∂μ := by
  have hr : Measurable (firstReturnTime T U) := measurable_firstReturnTime T.measurable hU
  have hUm : MeasurableSet (biRecurrentSet T U) := measurableSet_biRecurrentSet T hU
  have hlt : ∀ j, MeasurableSet {x | j < firstReturnTime T U x} := fun j =>
    hr (MeasurableSet.of_discrete (s := Ioi j))
  set B : ℕ → Set α := fun j => biRecurrentSet T U ∩ {x | j < firstReturnTime T U x} with hB
  have hBm : ∀ j, MeasurableSet (B j) := fun j => hUm.inter (hlt j)
  set S : ℕ → Set α := fun j => T.symm^[j] ⁻¹' B j with hS
  have hSm : ∀ j, MeasurableSet (S j) := fun j => (T.symm.measurable.iterate j) (hBm j)
  have hpre : ∀ j, T^[j] ⁻¹' S j = B j := fun j => by
    ext x
    show T.symm^[j] (T^[j] x) ∈ B j ↔ x ∈ B j
    rw [firstReturn_symm_iterate_iterate_self]
  have hsum : ∀ x, ∑ j ∈ Finset.range (firstReturnTime T U x), g (T^[j] x) =
      ∑' j, ({x | j < firstReturnTime T U x}).indicator (fun x => g (T^[j] x)) x := by
    intro x
    rw [tsum_eq_sum (s := Finset.range (firstReturnTime T U x))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Set.indicator_of_mem]
      simpa using hj
    · intro j hj
      rw [Set.indicator_of_notMem]
      simpa using hj
  rw [restrict_eq_restrict_biRecurrentSet hT hU]
  simp_rw [hsum]
  rw [lintegral_tsum (f := fun j x => ({x | j < firstReturnTime T U x}).indicator
    (fun x => g (T^[j] x)) x)
    fun j => ((hg.comp (T.measurable.iterate j)).indicator (hlt j)).aemeasurable]
  have hterm : ∀ j, ∫⁻ x in biRecurrentSet T U,
      ({x | j < firstReturnTime T U x}).indicator (fun x => g (T^[j] x)) x ∂μ =
        ∫⁻ y in S j, g y ∂μ := by
    intro j
    rw [lintegral_indicator (hlt j), Measure.restrict_restrict (hlt j), inter_comm]
    change ∫⁻ a in B j, g (T^[j] a) ∂μ = _
    rw [← hpre j]
    exact (hT.iterate j).setLIntegral_comp_preimage (hSm j) hg
  simp_rw [hterm]
  rw [← lintegral_iUnion hSm]
  · exact setLIntegral_le_lintegral _ _
  · intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact disjoint_tower_levels h
    · exact (disjoint_tower_levels h).symm

theorem lintegral_firstReturnTime_le {μ : Measure α} [IsFiniteMeasure μ] {T : α ≃ᵐ α}
    (hT : MeasurePreserving T μ μ) {U : Set α} (hU : MeasurableSet U) :
    ∫⁻ x in U, (firstReturnTime T U x : ℝ≥0∞) ∂μ ≤ μ univ := by
  have := lintegral_sum_range_firstReturnTime_le hT hU (g := fun _ => 1) measurable_const
  simpa using this

/-! ### Integrability over one return -/

theorem integrable_firstReturnTime {μ : Measure α} [IsFiniteMeasure μ] {T : α ≃ᵐ α}
    (hT : MeasurePreserving T μ μ) {U : Set α} (hU : MeasurableSet U) :
    Integrable (fun x => (firstReturnTime T U x : ℝ)) (μ.restrict U) := by
  refine ⟨((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp
    (measurable_firstReturnTime T.measurable hU)).aestronglyMeasurable, ?_⟩
  have h := lintegral_firstReturnTime_le hT hU
  simp only [HasFiniteIntegral, Real.enorm_natCast]
  exact lt_of_le_of_lt h (measure_lt_top μ univ)

private theorem measurable_birkhoffSum_firstReturnTime {T : α ≃ᵐ α} {U : Set α}
    (hU : MeasurableSet U) {f : α → ℝ} (hf : Measurable f) :
    Measurable fun x => birkhoffSum T f (firstReturnTime T U x) x := by
  have h1 : Measurable fun p : α × ℕ => birkhoffSum T f p.2 p.1 :=
    measurable_from_prod_countable_left fun n => by
      show Measurable fun x => ∑ j ∈ Finset.range n, f (T^[j] x)
      exact Finset.measurable_sum _ fun j _ => hf.comp (T.measurable.iterate j)
  exact h1.comp (measurable_id.prodMk (measurable_firstReturnTime T.measurable hU))

theorem integrable_birkhoffSum_firstReturnTime {μ : Measure α} [IsFiniteMeasure μ]
    {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) {U : Set α} (hU : MeasurableSet U)
    {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => birkhoffSum T f (firstReturnTime T U x) x) (μ.restrict U) := by
  have hfg := hf.aestronglyMeasurable.ae_eq_mk
  set f' := hf.aestronglyMeasurable.mk f with hf'
  have hf'm : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf'i : Integrable f' μ := hf.congr hfg
  have hF'm := measurable_birkhoffSum_firstReturnTime (T := T) hU hf'm
  have hae : ∀ᵐ x ∂μ, ∀ j, f (T^[j] x) = f' (T^[j] x) :=
    ae_all_iff.2 fun j => (hT.iterate j).quasiMeasurePreserving.ae_eq_comp hfg
  have hF'int : Integrable (fun x => birkhoffSum T f' (firstReturnTime T U x) x)
      (μ.restrict U) := by
    refine ⟨hF'm.aestronglyMeasurable, ?_⟩
    have htower := lintegral_sum_range_firstReturnTime_le hT hU (g := fun y => ‖f' y‖ₑ)
      hf'm.enorm
    calc ∫⁻ x, ‖birkhoffSum T f' (firstReturnTime T U x) x‖ₑ ∂(μ.restrict U)
        ≤ ∫⁻ x in U, ∑ j ∈ Finset.range (firstReturnTime T U x), ‖f' (T^[j] x)‖ₑ ∂μ :=
          lintegral_mono fun x => enorm_sum_le _ _
      _ ≤ ∫⁻ x, ‖f' x‖ₑ ∂μ := htower
      _ < ∞ := hf'i.2
  refine hF'int.congr ?_
  filter_upwards [ae_restrict_of_ae hae] with x hx
  exact Finset.sum_congr rfl fun j _ => (hx j).symm

/-! ### The law of large numbers for return times -/

theorem ae_tendsto_returnTimeSum_div {μ : Measure α} [IsFiniteMeasure μ] {T : α ≃ᵐ α}
    (hT : MeasurePreserving T μ μ) {U : Set α} (hU : MeasurableSet U) :
    ∀ᵐ x ∂(μ.restrict U), Tendsto (fun k : ℕ => (returnTimeSum T U k x : ℝ) / k) atTop
      (𝓝 ((μ.restrict U)[fun y => (firstReturnTime T U y : ℝ) |
        MeasurableSpace.invariants (inducedEquiv T hU)] x)) := by
  have hB := AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp
    (measurePreserving_inducedEquiv hT hU) (integrable_firstReturnTime hT hU)
  filter_upwards [hB, ae_restrict_mem_biRecurrentSet hT hU] with x hx hxr
  refine hx.congr fun k => ?_
  rw [birkhoffAverage, returnTimeSum_eq_birkhoffSum_inducedEquiv T hU hxr k, smul_eq_mul,
    div_eq_inv_mul]
  simp [birkhoffSum]

end AhlbergHoffman.A2.PartE
