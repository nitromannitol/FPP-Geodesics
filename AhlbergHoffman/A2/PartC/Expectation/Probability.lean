/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Finite probability counts for the midpoint expectation bound

The lower estimate loses the central-wedge and radius errors separately.
The upper estimate also retains the probability of endpoint failure.
No independence is assumed among the translated events.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators Classical

namespace AhlbergHoffman.A2.PartC

noncomputable def expectationEventCount {Ω ι : Type*} [Fintype ι]
    (A : ι → Set Ω) (ω : Ω) : ℝ≥0∞ :=
  ∑ i, (A i).indicator 1 ω

theorem expectation_eventCount_eq_card {Ω ι : Type*} [Fintype ι]
    (A : ι → Set Ω) (ω : Ω) :
    expectationEventCount A ω =
      ((Finset.univ.filter fun i => ω ∈ A i).card : ℝ≥0∞) := by
  classical
  simp only [expectationEventCount, indicator_apply, Pi.one_apply, Finset.sum_boole]

theorem expectation_eventCount_le {Ω ι : Type*} [Fintype ι]
    (A : ι → Set Ω) (ω : Ω) : expectationEventCount A ω ≤ Fintype.card ι := by
  classical
  rw [expectation_eventCount_eq_card]
  exact_mod_cast (Finset.card_filter_le Finset.univ (fun i => ω ∈ A i))

theorem expectation_lintegral_eventCount {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) :
    ∫⁻ ω, expectationEventCount A ω ∂P = ∑ i, P (A i) := by
  classical
  calc
    _ = ∑ i, ∫⁻ ω, (A i).indicator (1 : Ω → ℝ≥0∞) ω ∂P :=
      lintegral_finsetSum Finset.univ
        (f := fun i ω => (A i).indicator (1 : Ω → ℝ≥0∞) ω)
        (fun i _ => measurable_const.indicator (hA i))
    _ = _ := Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hA i)

theorem expectation_eventCount_upper {Ω ι : Type*} [Fintype ι]
    (I F : ι → Set Ω) (E : Set Ω) (C : ℕ) (ω : Ω)
    (hcard : (Finset.univ.filter fun i => ω ∈ I i ∧ ω ∈ E ∧ ω ∉ F i).card ≤ C) :
    expectationEventCount I ω ≤ C +
      (Fintype.card ι : ℝ≥0∞) * Eᶜ.indicator 1 ω + expectationEventCount F ω := by
  classical
  by_cases hE : ω ∈ E
  · let J : ι → Set Ω := fun i => {ω | ω ∈ I i ∧ ω ∈ E ∧ ω ∉ F i}
    have hbound : expectationEventCount J ω ≤ C := by
      simp only [expectationEventCount, indicator_apply, Pi.one_apply, Finset.sum_boole,
        J, mem_ofPred_eq]
      exact_mod_cast hcard
    have hpoint (i : ι) : (I i).indicator (1 : Ω → ℝ≥0∞) ω ≤
        (J i).indicator 1 ω + (F i).indicator 1 ω := by
      by_cases hI : ω ∈ I i
      · by_cases hF : ω ∈ F i
        · simp only [indicator_of_mem hI, Pi.one_apply, indicator_of_mem hF]
          exact le_add_self
        · have hJ : ω ∈ J i := ⟨hI, hE, hF⟩
          simp only [indicator_of_mem hI, indicator_of_mem hJ,
            indicator_of_notMem hF, Pi.one_apply, add_zero, le_refl]
      · simp only [indicator_of_notMem hI, zero_le]
    calc
      expectationEventCount I ω ≤ expectationEventCount J ω + expectationEventCount F ω := by
        simpa only [expectationEventCount, Finset.sum_add_distrib] using
          (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i))
      _ ≤ C + expectationEventCount F ω := add_le_add hbound le_rfl
      _ = _ := by
        have hEc : ω ∉ Eᶜ := fun h => h hE
        simp only [indicator_of_notMem hEc, mul_zero, add_zero]
  · calc
      expectationEventCount I ω ≤ Fintype.card ι := expectation_eventCount_le I ω
      _ ≤ C + Fintype.card ι + expectationEventCount F ω :=
        (le_add_self : (Fintype.card ι : ℝ≥0∞) ≤ C + Fintype.card ι).trans le_self_add
      _ = _ := by
        have hEc : ω ∈ Eᶜ := hE
        simp only [indicator_of_mem hEc, Pi.one_apply, mul_one]

theorem expectation_sum_prob_upper {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (I F : ι → Set Ω) (E : Set Ω) (C : ℕ)
    (hI : ∀ i, MeasurableSet (I i)) (hF : ∀ i, MeasurableSet (F i))
    (hE : MeasurableSet E)
    (hcard : ∀ᵐ ω ∂P,
      (Finset.univ.filter fun i => ω ∈ I i ∧ ω ∈ E ∧ ω ∉ F i).card ≤ C) :
    ∑ i, P (I i) ≤ (C : ℝ≥0∞) + (Fintype.card ι : ℝ≥0∞) * P Eᶜ + ∑ i, P (F i) := by
  have hpoint : ∀ᵐ ω ∂P, expectationEventCount I ω ≤ (C : ℝ≥0∞) +
      (Fintype.card ι : ℝ≥0∞) * Eᶜ.indicator 1 ω + expectationEventCount F ω :=
    hcard.mono fun ω hω => expectation_eventCount_upper I F E C ω hω
  rw [← expectation_lintegral_eventCount P I hI]
  apply (lintegral_mono_ae hpoint).trans
  have hEc : Measurable (Eᶜ.indicator (1 : Ω → ℝ≥0∞)) :=
    measurable_const.indicator hE.compl
  have htotal : (∫⁻ ω, (C : ℝ≥0∞) + (Fintype.card ι : ℝ≥0∞) *
      Eᶜ.indicator 1 ω + expectationEventCount F ω ∂P) =
      C + (Fintype.card ι : ℝ≥0∞) * P Eᶜ + ∑ i, P (F i) := by
    calc
      _ = (∫⁻ ω, (C : ℝ≥0∞) + (Fintype.card ι : ℝ≥0∞) * Eᶜ.indicator 1 ω ∂P) +
          ∫⁻ ω, expectationEventCount F ω ∂P :=
        lintegral_add_left (f := fun ω : Ω => (C : ℝ≥0∞) +
          (Fintype.card ι : ℝ≥0∞) * Eᶜ.indicator 1 ω)
          (measurable_const.add (measurable_const.mul hEc)) _
      _ = _ := by
        rw [lintegral_add_left (f := fun _ : Ω => (C : ℝ≥0∞)) measurable_const,
          lintegral_const_mul (Fintype.card ι : ℝ≥0∞) hEc, lintegral_const,
          measure_univ, mul_one, lintegral_indicator_one hE.compl,
          expectation_lintegral_eventCount P F hF]
  exact htotal.le

theorem expectation_sum_prob_lower {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (A : Set Ω) (I : ι → Set Ω) (δ : ℝ≥0∞)
    (hI : ∀ i, P A ≤ P (I i) + δ) :
    (Fintype.card ι : ℝ≥0∞) * P A ≤ ∑ i, P (I i) + (Fintype.card ι : ℝ≥0∞) * δ := by
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hI i)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] using hsum

/-- The central/radius error and the endpoint error remain separate in the combined estimate. -/
theorem expectation_combined_prob_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set Ω) (I F : ι → Set Ω) (E : Set Ω) (C : ℕ) (δ : ℝ≥0∞)
    (hI : ∀ i, MeasurableSet (I i)) (hF : ∀ i, MeasurableSet (F i))
    (hE : MeasurableSet E) (hlower : ∀ i, P A ≤ P (I i) + δ)
    (hcard : ∀ᵐ ω ∂P,
      (Finset.univ.filter fun i => ω ∈ I i ∧ ω ∈ E ∧ ω ∉ F i).card ≤ C) :
    (Fintype.card ι : ℝ≥0∞) * P A ≤
      C + (Fintype.card ι : ℝ≥0∞) * (δ + P Eᶜ) + ∑ i, P (F i) := by
  calc
    _ ≤ ∑ i, P (I i) + (Fintype.card ι : ℝ≥0∞) * δ :=
      expectation_sum_prob_lower P A I δ hlower
    _ ≤ ((C : ℝ≥0∞) + (Fintype.card ι : ℝ≥0∞) * P Eᶜ + ∑ i, P (F i)) +
        (Fintype.card ι : ℝ≥0∞) * δ :=
      add_le_add (expectation_sum_prob_upper P I F E C hI hF hE hcard) le_rfl
    _ = _ := by rw [mul_add]; ac_rfl

theorem expectation_tendsto_measure_iUnion_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (A : ι → ℕ → Set Ω)
    (hA : ∀ i, Tendsto (fun k => P (A i k)) atTop (𝓝 0)) :
    Tendsto (fun k => P (⋃ i, A i k)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun k => ∑ i, P (A i k)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hA i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun k => measure_iUnion_fintype_le P (fun i => A i k))

end AhlbergHoffman.A2.PartC
