/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.PathCount
public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.Parameters

/-! # Endpoint events from fixed prefix and merger parameters -/

@[expose] public section

open MeasureTheory Filter Set SimpleGraph
open scoped Topology ENNReal Classical BigOperators

namespace AhlbergHoffman.A2.PartC

theorem expectationEnd_eventually_far (z : ℕ → ℤ × ℤ)
    (hz : Tendsto (fun k => ‖toPlane (z k)‖) atTop atTop) (K : ℕ) :
    ∀ᶠ k in atTop, (K : ℤ) ≤ max |(z k).1| |(z k).2| := by
  filter_upwards [hz.eventually (eventually_gt_atTop (2 * (K : ℝ)))] with k hk
  have h1 : |((z k).1 : ℝ)| ≤ ((max |(z k).1| |(z k).2| : ℤ) : ℝ) := by
    exact_mod_cast (le_max_left |(z k).1| |(z k).2|)
  have h2 : |((z k).2 : ℝ)| ≤ ((max |(z k).1| |(z k).2| : ℤ) : ℝ) := by
    exact_mod_cast (le_max_right |(z k).1| |(z k).2|)
  have hn := R418.norm_toPlane_le_abs_add_abs (z k)
  have hK : (K : ℝ) ≤ ((max |(z k).1| |(z k).2| : ℤ) : ℝ) := by
    linarith only [hk, hn, h1, h2]
  exact_mod_cast hK

theorem expectationEnd_measure_six_union_le (P : Measure Config)
    (A B C D E F : Set Config) :
    P (A ∪ B ∪ C ∪ D ∪ E ∪ F) ≤ P A + P B + P C + P D + P E + P F := by
  apply (measure_union_le _ _).trans
  refine add_le_add ?_ le_rfl
  apply (measure_union_le _ _).trans
  refine add_le_add ?_ le_rfl
  apply (measure_union_le _ _).trans
  refine add_le_add ?_ le_rfl
  apply (measure_union_le _ _).trans
  refine add_le_add ?_ le_rfl
  exact measure_union_le _ _

theorem expectationEnd_assemble_count (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    (G H : Fin 6 → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ s, IsCoalescingFamily P (G s)) (hH : ∀ s, IsCoalescingFamily P (H s))
    (R S : Fin 6 → Config → ℕ → ℤ × ℤ) (E F : Config → ℕ → ℤ × ℤ)
    (hRm : ∀ j n, Measurable fun ω => R j ω n)
    (hSm : ∀ j n, Measurable fun ω => S j ω n)
    (hR : ∀ᵐ ω ∂P, (∀ j, R j ω ∈ rays ω 0) ∧ E ω ∈ rays ω 0 ∧
      ∀ a b : Fin 6, a < b → EndsCCW (R b ω) (E ω) (R a ω))
    (hS : ∀ᵐ ω ∂P, (∀ j, S j ω ∈ rays ω 0) ∧ F ω ∈ rays ω 0 ∧
      ∀ a b : Fin 6, a < b → EndsCCW (S b ω) (F ω) (S a ω))
    (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop)
    (hlen : Tendsto (fun k => ‖toPlane (v k - u k)‖) atTop atTop)
    {M : ℕ} (x : Fin M → ℤ × ℤ) (I : Fin M → ℕ → Set Config)
    (hI : ∀ k i, ∀ ω ∈ I i k, x i ∈ geoSet ω (u k + x i) (v k + x i) ∧
      ∀ j, j ≠ i → x j ∉ geoSet ω (u k + x i) (v k + x i))
    (hbackR : ∀ i, Tendsto (fun k => P
      (expectationEnd_wedgeEvent (R 5) (R 0) (u k + x i) (v k - u k))) atTop (𝓝 0))
    (hbackS : ∀ i, Tendsto (fun k => P
      (expectationEnd_wedgeEvent (S 5) (S 0) (v k + x i) (u k - v k))) atTop (𝓝 0))
    (m K : ℕ) {ε : ℝ}
    (hprob : P (⋃ s, (expectationMergerEvent (G s) x m)ᶜ) +
      P (⋃ s, (expectationMergerEvent (H s) x m)ᶜ) +
      (M : ℝ≥0∞) * (P (expectationEnd_prefixEvent G R m K)ᶜ +
        P (expectationEnd_prefixEvent H S m K)ᶜ) ≤ ENNReal.ofReal ε) :
    ∃ A : ℕ → Set Config, (∀ k, MeasurableSet (A k)) ∧
      (∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧
        ∀ k, P (A k)ᶜ ≤ ENNReal.ofReal ε + e k) ∧
      ∀ᶠ k in atTop, ∀ᵐ ω ∂P,
        (Finset.univ.filter fun i => ω ∈ I i k ∧ ω ∈ A k ∧
          ω ∉ expectationEnd_mainEvent R S (x i) (u k) (v k)).card ≤ 36 := by
  classical
  let MG := ⋃ s, (expectationMergerEvent (G s) x m)ᶜ
  let MH := ⋃ s, (expectationMergerEvent (H s) x m)ᶜ
  let QG := expectationEnd_prefixEvent G R m K
  let QH := expectationEnd_prefixEvent H S m K
  let L (k : ℕ) := ⋃ i, expectationEnd_wedgeEvent (R 5) (R 0) (u k + x i) (v k - u k)
  let T (k : ℕ) := ⋃ i, expectationEnd_wedgeEvent (S 5) (S 0) (v k + x i) (u k - v k)
  let A (k : ℕ) := (latticeShift (u k) ⁻¹' MG ∪ latticeShift (v k) ⁻¹' MH ∪
    (⋃ i, latticeShift (u k + x i) ⁻¹' QGᶜ) ∪ (⋃ i, latticeShift (v k + x i) ⁻¹' QHᶜ) ∪
      L k ∪ T k)ᶜ
  have hMG : MeasurableSet MG := MeasurableSet.iUnion fun s =>
    (expectation_measurableSet_mergerEvent (hG s).1 x m).compl
  have hMH : MeasurableSet MH := MeasurableSet.iUnion fun s =>
    (expectation_measurableSet_mergerEvent (hH s).1 x m).compl
  have hQG : MeasurableSet QG := expectationEnd_measurableSet_prefixEvent G R
    (fun s => (hG s).1) hRm m K
  have hQH : MeasurableSet QH := expectationEnd_measurableSet_prefixEvent H S
    (fun s => (hH s).1) hSm m K
  have hLm (k : ℕ) : MeasurableSet (L k) := MeasurableSet.iUnion fun _ =>
    expectationEnd_measurableSet_wedgeEvent _ _ (hRm 5) (hRm 0) _ _
  have hTm (k : ℕ) : MeasurableSet (T k) := MeasurableSet.iUnion fun _ =>
    expectationEnd_measurableSet_wedgeEvent _ _ (hSm 5) (hSm 0) _ _
  refine ⟨A, ?_, ?_, ?_⟩
  · intro k
    have ha := (hMG.preimage (measurable_latticeShift (u k))).union
      (hMH.preimage (measurable_latticeShift (v k)))
    have hb := ha.union (MeasurableSet.iUnion fun i : Fin M =>
      hQG.compl.preimage (measurable_latticeShift (u k + x i)))
    have hc := hb.union (MeasurableSet.iUnion fun i : Fin M =>
      hQH.compl.preimage (measurable_latticeShift (v k + x i)))
    exact ((hc.union (hLm k)).union (hTm k)).compl
  · refine ⟨fun k => P (L k) + P (T k), ?_, fun k => ?_⟩
    · simpa only [add_zero] using
        (expectation_tendsto_measure_iUnion_zero P _ hbackR).add
          (expectation_tendsto_measure_iUnion_zero P _ hbackS)
    · change P (_ᶜ)ᶜ ≤ _
      rw [compl_compl]
      apply (expectationEnd_measure_six_union_le P _ _ _ _ _ _).trans
      rw [expectationShift_measure_preimage P hP, expectationShift_measure_preimage P hP]
      calc
        P MG + P MH + P (⋃ i, latticeShift (u k + x i) ⁻¹' QGᶜ) +
            P (⋃ i, latticeShift (v k + x i) ⁻¹' QHᶜ) + P (L k) + P (T k) ≤
            P MG + P MH + (M : ℝ≥0∞) * P QGᶜ + (M : ℝ≥0∞) * P QHᶜ + P (L k) + P (T k) := by
          gcongr
          · simpa only [Fintype.card_fin] using
              expectationShift_measure_iUnion_le P hP (fun i => u k + x i) QGᶜ
          · simpa only [Fintype.card_fin] using
              expectationShift_measure_iUnion_le P hP (fun i => v k + x i) QHᶜ
        _ = (P MG + P MH + (M : ℝ≥0∞) * (P QGᶜ + P QHᶜ)) + (P (L k) + P (T k)) := by
          rw [mul_add]
          ac_rfl
        _ ≤ ENNReal.ofReal ε + (P (L k) + P (T k)) := add_le_add hprob le_rfl
  · have hlarge := (huv.eventually (eventually_gt_atTop (m : ℤ))).and
      (expectationEnd_eventually_far (fun k => v k - u k) hlen K)
    filter_upwards [hlarge] with k hk
    have hcovG : ∀ᵐ ω ∂P, ∀ s x z, G s (latticeShift z ω) x = fun n => G s ω (x + z) n - z :=
      ae_all_iff.mpr fun s => (hG s).2.2.1
    have hcovH : ∀ᵐ ω ∂P, ∀ s x z, H s (latticeShift z ω) x = fun n => H s ω (x + z) n - z :=
      ae_all_iff.mpr fun s => (hH s).2.2.1
    have hRshift := ae_all_iff.mpr fun i : Fin M =>
      (hP.ergodic.1 (u k + x i)).quasiMeasurePreserving.ae hR
    have hSshift := ae_all_iff.mpr fun i : Fin M =>
      (hP.ergodic.1 (v k + x i)).quasiMeasurePreserving.ae hS
    filter_upwards [ae_isMetricConfig P hP, hcovG, hcovH, hRshift, hSshift]
      with ω hω hcg hch hr hs
    rw [Finset.filter_congr_decidable]
    by_cases he : ω ∈ A k
    · have he' : ω ∉ latticeShift (u k) ⁻¹' MG ∧ ω ∉ latticeShift (v k) ⁻¹' MH ∧
          ω ∉ (⋃ i, latticeShift (u k + x i) ⁻¹' QGᶜ) ∧
          ω ∉ (⋃ i, latticeShift (v k + x i) ⁻¹' QHᶜ) ∧ ω ∉ L k ∧ ω ∉ T k := by
        simpa only [A, mem_compl_iff, mem_union, not_or, and_assoc] using he
      apply expectationEnd_pathwise_count hω G H R S E F hcg hch x (u k) (v k) m K
      · intro s
        by_contra hbad
        exact he'.1 (mem_iUnion.mpr ⟨s, hbad⟩)
      · intro s
        by_contra hbad
        exact he'.2.1 (mem_iUnion.mpr ⟨s, hbad⟩)
      · exact hr
      · exact hs
      · intro i
        by_contra hn
        exact he'.2.2.1 (mem_iUnion.mpr ⟨i, hn⟩)
      · intro i
        by_contra hn
        exact he'.2.2.2.1 (mem_iUnion.mpr ⟨i, hn⟩)
      · intro i hi
        exact he'.2.2.2.2.1 (mem_iUnion.mpr ⟨i, hi⟩)
      · intro i hi
        exact he'.2.2.2.2.2 (mem_iUnion.mpr ⟨i, hi⟩)
      · exact hk.2
      · simpa only [show u k - v k = -(v k - u k) by abel,
          Prod.fst_neg, Prod.snd_neg, abs_neg] using hk.2
      · exact hk.1.trans_le (min_le_left _ _)
      · exact hk.1.trans_le (min_le_right _ _)
      · intro i hi
        exact (hI k i ω (Finset.mem_filter.mp hi).2.1).1
      · intro i hi j _ hij
        exact (hI k i ω (Finset.mem_filter.mp hi).2.1).2 j hij.symm
      · intro i hi
        exact (Finset.mem_filter.mp hi).2.2.2
    · have hJ : (Finset.univ.filter fun i => ω ∈ I i k ∧ ω ∈ A k ∧
          ω ∉ expectationEnd_mainEvent R S (x i) (u k) (v k)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ hi => he hi.2.1
      rw [hJ]
      exact Nat.zero_le _

end AhlbergHoffman.A2.PartC
