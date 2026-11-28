/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.NonAffine.MixtureLimit.EmpPoint

/-!
# The shift inequality for the mixtures `Q_m^#`
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

instance mixtureLimit_borelSpace_cocycle : BorelSpace CocycleSpace := Prod.borelSpace

instance mixtureLimit_borelSpace_state : BorelSpace (Config × CocycleSpace) := Prod.borelSpace

theorem continuous_jointShift_cocycle (z : ℤ × ℤ) :
    Continuous (jointShift z : Config × CocycleSpace → Config × CocycleSpace) := by
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_pi fun _ => continuous_apply _).comp continuous_fst
  · refine Continuous.prodMk ?_ ?_
    · refine continuous_pi fun x => continuous_pi fun y => ?_
      exact (continuous_apply (y + z)).comp ((continuous_apply (x + z)).comp
        (continuous_fst.comp continuous_snd))
    · exact continuous_pi fun x => (continuous_apply _).comp (continuous_snd.comp continuous_snd)

theorem empMixture_shift_le {P : Measure Config} [IsProbabilityMeasure P]
    {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hHm : ∀ x k, Measurable fun ω => H ω x k)
    {B : Config → ℤ × ℤ → ℤ × ℤ → ℝ} (hBm : ∀ x y, Measurable fun ω => B ω x y)
    {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S) (N : ℕ) (hq0 : (P.prod (uniformBox N)) S ≠ 0) (z : ℤ × ℤ)
    {A : Set (Config × CocycleSpace)} (hA : MeasurableSet A) :
    empMixture P H hHm B hBm S hS N (pos_iff_ne_zero.2 hq0) (jointShift z ⁻¹' A) ≤ empMixture P H hHm B hBm S hS N (pos_iff_ne_zero.2 hq0) A +
      ((((boxFinset N).image (· + z)) \ boxFinset N).card : ℝ≥0∞) / ((boxFinset N).card : ℝ≥0∞) := by
  classical
  have hA' : MeasurableSet (jointShift z ⁻¹' A) :=
    (continuous_jointShift_cocycle z).measurable hA
  set μ := P.prod (uniformBox N) with hμ
  set q := μ S with hq
  have hqtop : q ≠ ⊤ := measure_ne_top _ _
  set t : ℤ × ℤ → ℝ≥0∞ := fun j =>
    μ ((fun p : Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + j)) ⁻¹' A ∩ S) with ht
  have htq : ∀ j, t j ≤ q := fun j => measure_mono inter_subset_right
  have hpre : ∀ k : ℤ × ℤ, (fun p : Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + k)) ⁻¹'
      (jointShift z ⁻¹' A) = (fun p : Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + (k + z))) ⁻¹' A := by
    intro k
    ext p
    simp only [mem_preimage, jointShift_empPoint, add_assoc]
  rw [empMixture_apply P hHm hBm hS (pos_iff_ne_zero.2 hq0) hA', empMixture_apply P hHm hBm hS (pos_iff_ne_zero.2 hq0) hA]
  simp only [hpre]
  have hsum : ∑ k ∈ boxFinset N, t (k + z) = ∑ j ∈ (boxFinset N).image (· + z), t j := by
    rw [Finset.sum_image]
    intro a _ b _ h
    exact add_right_cancel h
  set D := ((boxFinset N).image (· + z)) \ boxFinset N with hD
  have h1 : ∑ j ∈ (boxFinset N).image (· + z), t j ≤ ∑ j ∈ boxFinset N, t j + D.card * q := by
    calc ∑ j ∈ (boxFinset N).image (· + z), t j ≤ ∑ j ∈ boxFinset N ∪ D, t j := by
          refine Finset.sum_le_sum_of_subset ?_
          intro j hj
          by_cases h : j ∈ boxFinset N
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hj, h⟩)
      _ ≤ ∑ j ∈ boxFinset N, t j + ∑ j ∈ D, t j := by
          have := Finset.sum_union_inter (s₁ := boxFinset N) (s₂ := D) (f := t)
          calc _ ≤ ∑ j ∈ boxFinset N ∪ D, t j + ∑ j ∈ boxFinset N ∩ D, t j := le_self_add
            _ = _ := this
      _ ≤ ∑ j ∈ boxFinset N, t j + D.card * q := by
          gcongr
          calc ∑ j ∈ D, t j ≤ ∑ j ∈ D, q := Finset.sum_le_sum fun j _ => htq j
            _ = D.card * q := by simp [Finset.sum_const, nsmul_eq_mul]
  have hc0 : ((boxFinset N).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (card_boxFinset_pos N).ne'
  have hqq : q⁻¹ * q = 1 := ENNReal.inv_mul_cancel hq0 hqtop
  calc q⁻¹ * (((boxFinset N).card : ℝ≥0∞)⁻¹ * ∑ k ∈ boxFinset N, t (k + z))
      ≤ q⁻¹ * (((boxFinset N).card : ℝ≥0∞)⁻¹ * (∑ j ∈ boxFinset N, t j + D.card * q)) := by
        rw [hsum]; gcongr
    _ = q⁻¹ * (((boxFinset N).card : ℝ≥0∞)⁻¹ * ∑ j ∈ boxFinset N, t j) +
        (D.card : ℝ≥0∞) / (boxFinset N).card * (q⁻¹ * q) := by
        rw [mul_add, mul_add, div_eq_mul_inv]; ring
    _ = _ := by rw [hqq, mul_one]

end AhlbergHoffman.A2.PartD
