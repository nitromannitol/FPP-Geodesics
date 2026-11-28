/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.TvBoundAux2

/-!
# Finite coordinate weights on product measures

The box formula and uniqueness argument below concern finite measures, so their
coordinate weights need not integrate to one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

open Classical in
/-- A box integral with finitely many coordinate weights factors over their union. -/
theorem posterior_box_integral {ι X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (ν : Measure X) [IsProbabilityMeasure ν] (s b : Finset ι)
    (v : ι → X → Z) (hv : ∀ i, Measurable (v i))
    (f : ι → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (t : ι → Set Z) (ht : ∀ i, MeasurableSet (t i)) :
    (∫⁻ ω in (fun ω i => v i (ω i)) ⁻¹' Set.pi (b : Set ι) t,
      ∏ i ∈ s, f i (ω i) ∂Measure.infinitePi (fun _ : ι => ν)) =
    ∏ i ∈ s ∪ b, ∫⁻ x,
      (if i ∈ b then (v i ⁻¹' t i).indicator (fun _ => (1 : ℝ≥0∞)) x else 1) *
        (if i ∈ s then f i x else 1) ∂ν := by
  classical
  let g : ι → X → ℝ≥0∞ := fun i x =>
    (if i ∈ b then (v i ⁻¹' t i).indicator (fun _ => 1) x else 1) *
      (if i ∈ s then f i x else 1)
  have hg (i : ι) : Measurable (g i) := by
    dsimp only [g]
    apply Measurable.mul
    · split_ifs
      · exact measurable_const.indicator ((hv i) (ht i))
      · exact measurable_const
    · split_ifs
      · exact hf i
      · exact measurable_const
  have hm : Measurable (fun ω : ι → X => fun i => v i (ω i)) :=
    measurable_pi_iff.2 fun i => (hv i).comp (measurable_pi_apply i)
  rw [← lintegral_indicator (hm (.pi b.countable_toSet fun i _ => ht i))]
  have heq : ((fun (ω : ι → X) i => v i (ω i)) ⁻¹' Set.pi (b : Set ι) t).indicator
      (fun ω => ∏ i ∈ s, f i (ω i)) = fun ω => ∏ i ∈ s ∪ b, g i (ω i) := by
    funext ω
    by_cases hω : (fun i => v i (ω i)) ∈ Set.pi (b : Set ι) t
    · rw [indicator_of_mem (show ω ∈ (fun ω i => v i (ω i)) ⁻¹' Set.pi (b : Set ι) t from hω)]
      calc
        (∏ i ∈ s, f i (ω i)) = ∏ i ∈ s, g i (ω i) := by
          apply Finset.prod_congr rfl
          intro i hi
          by_cases hib : i ∈ b
          · simp only [g, hib, hi, ite_true,
              indicator_of_mem (show ω i ∈ v i ⁻¹' t i from hω i hib), one_mul]
          · simp only [g, hib, hi, ite_true, ite_false, one_mul]
        _ = ∏ i ∈ s ∪ b, g i (ω i) := by
          apply Finset.prod_subset Finset.subset_union_left
          intro i hi hni
          have hib : i ∈ b := (Finset.mem_union.1 hi).resolve_left hni
          simp only [g, hib, hni, ite_true, ite_false,
            indicator_of_mem (show ω i ∈ v i ⁻¹' t i from hω i hib), mul_one]
    · rw [indicator_of_notMem (show ω ∉ (fun ω i => v i (ω i)) ⁻¹' Set.pi (b : Set ι) t from hω)]
      have hn : ∃ i ∈ b, v i (ω i) ∉ t i := by
        simpa only [mem_pi, not_forall, exists_prop, Finset.mem_coe] using hω
      obtain ⟨i, hi, hni⟩ := hn
      symm
      apply Finset.prod_eq_zero (Finset.mem_union_right s hi)
      simp only [g, hi, ite_true,
        indicator_of_notMem (show ω i ∉ v i ⁻¹' t i from hni), zero_mul]
  rw [heq, tv_lintegral_product ν (s ∪ b) g hg]

/-- Equality of one-coordinate weighted laws gives equality of the weighted product laws. -/
theorem posterior_weighted_map {ι X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (ν : Measure X) [IsProbabilityMeasure ν] (s : Finset ι)
    (v : ι → X → Z) (hv : ∀ i, Measurable (v i))
    (f g : ι → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hf1 : ∀ i ∈ s, ∀ x, f i x ≤ 1)
    (heq : ∀ i ∈ s, ∀ T : Set Z, MeasurableSet T →
      (∫⁻ x in v i ⁻¹' T, f i x ∂ν) = ∫⁻ x in v i ⁻¹' T, g i x ∂ν) :
    ((Measure.infinitePi (fun _ : ι => ν)).withDensity
      (fun ω => ∏ i ∈ s, f i (ω i))).map (fun ω i => v i (ω i)) =
    ((Measure.infinitePi (fun _ : ι => ν)).withDensity
      (fun ω => ∏ i ∈ s, g i (ω i))).map (fun ω i => v i (ω i)) := by
  classical
  have hm : Measurable (fun ω : ι → X => fun i => v i (ω i)) :=
    measurable_pi_iff.2 fun i => (hv i).comp (measurable_pi_apply i)
  let C := squareCylinders fun _ : ι => {T : Set Z | MeasurableSet T}
  apply Measure.ext_of_generateFrom_of_iUnion C (fun _ => univ)
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => isPiSystem_measurableSet) (fun _ => MeasurableSet.univ))
    (by exact Set.iUnion_const univ)
  · intro n
    exact ⟨∅, fun _ => univ, by simp, by simp⟩
  · intro n
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _ : ι → X, (1 : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ι => ν) :=
        lintegral_mono fun ω => Finset.prod_le_one (fun i hi => hf1 i hi (ω i))
      _ < ⊤ := by simp
  · rintro _ ⟨b, t, ht, rfl⟩
    have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (mem_univ i)
    rw [Measure.map_apply hm (.pi b.countable_toSet fun i _ => ht' i),
      Measure.map_apply hm (.pi b.countable_toSet fun i _ => ht' i),
      withDensity_apply _ (hm (.pi b.countable_toSet fun i _ => ht' i)),
      withDensity_apply _ (hm (.pi b.countable_toSet fun i _ => ht' i)),
      posterior_box_integral ν s b v hv f hf t ht',
      posterior_box_integral ν s b v hv g hg t ht']
    apply Finset.prod_congr rfl
    intro i hi
    by_cases his : i ∈ s
    · by_cases hib : i ∈ b
      · simp only [his, hib, ite_true]
        have hmul (w : X → ℝ≥0∞) :
            (fun x => (v i ⁻¹' t i).indicator (fun _ => (1 : ℝ≥0∞)) x * w x) =
              (v i ⁻¹' t i).indicator w := by
          funext x
          by_cases hx : x ∈ v i ⁻¹' t i <;> simp [hx]
        rw [hmul, hmul, lintegral_indicator ((hv i) (ht' i)),
          lintegral_indicator ((hv i) (ht' i))]
        exact heq i his (t i) (ht' i)
      · simp only [his, hib, ite_true, ite_false, one_mul]
        simpa only [preimage_univ, Measure.restrict_univ] using heq i his univ MeasurableSet.univ
    · simp only [his, ite_false]

end AhlbergHoffman.Bigeo.Part2
