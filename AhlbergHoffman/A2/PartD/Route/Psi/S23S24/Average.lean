/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.S23S24.Count
public import AhlbergHoffman.A2.PartD.Route.Psi.S5S10
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurableBorel

/-!
# The stationarity average of the hit set
-/

@[expose] public section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.A2.PartD

/-- The Borel version of the event `0 ∈ hitSet ω U`, with the cell masses set to `0` off the
metric event. -/
def s24Set (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ) (k : ℕ)
    (α ε : ℝ) (N : ℕ) (U : ℤ × ℤ) : Set Config :=
  {ω | (0 : ℤ × ℤ) ∈ cellBlock N U 0 ∧ K0 ω ≤ k ∧
    flowB_cm M Gm N U 0 a0 ω ∈ Ioo (α - ε) (α + ε) ∧
    flowB_cm M Gm N U 0 b0 ω ∈ Ioo (α - ε) (α + ε)}

theorem s24_measurableSet_set (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : Measurable Gm)
    {a0 b0 : Config → ℕ → ℤ × ℤ} (ha0 : ∀ i, Measurable fun ω => a0 ω i)
    (hb0 : ∀ i, Measurable fun ω => b0 ω i) {K0 : Config → ℕ} (hK0 : Measurable K0)
    (k : ℕ) (α ε : ℝ) (N : ℕ) (U : ℤ × ℤ) :
    MeasurableSet (s24Set M Gm a0 b0 K0 k α ε N U) := by
  have hGc : ∀ x k, Measurable fun ω => Gm ω x k := fun x k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hGm)
  have hA : Measurable (flowB_cm M Gm N U 0 a0) :=
    flowB_measurable_cm M hM hGc N U 0 (measurable_pi_iff.2 ha0)
  have hB : Measurable (flowB_cm M Gm N U 0 b0) :=
    flowB_measurable_cm M hM hGc N U 0 (measurable_pi_iff.2 hb0)
  have e : s24Set M Gm a0 b0 K0 k α ε N U = {_ω | (0 : ℤ × ℤ) ∈ cellBlock N U 0} ∩
      ({ω | K0 ω ≤ k} ∩ (flowB_cm M Gm N U 0 a0 ⁻¹' Ioo (α - ε) (α + ε) ∩
        flowB_cm M Gm N U 0 b0 ⁻¹' Ioo (α - ε) (α + ε))) := by
    ext ω; simp [s24Set, and_assoc]
  rw [e]
  exact (MeasurableSet.const _).inter ((hK0 (measurableSet_Iic (a := k)) : MeasurableSet (K0 ⁻¹' Iic k)).inter
    ((hA measurableSet_Ioo).inter (hB measurableSet_Ioo)))

theorem s24_mem_iff {ω : Config} (hω : IsMetricConfig ω)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ) (k : ℕ)
    (α ε : ℝ) (N : ℕ) (U : ℤ × ℤ) :
    (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N ω U ↔ ω ∈ s24Set M Gm a0 b0 K0 k α ε N U := by
  simp [hitSet, s24Set, flowB_cm, hω, latticeShift_zero]

theorem s24_ae_eq_set (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ) (k : ℕ)
    (α ε : ℝ) (N : ℕ) (U : ℤ × ℤ) :
    {ω | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N ω U} =ᵐ[P]
      s24Set M Gm a0 b0 K0 k α ε N U := by
  filter_upwards [ae_isMetricConfig P hP] with ω hω
  apply propext
  simp [hitSet, s24Set, flowB_cm, hω, latticeShift_zero]

theorem s24_blockOrigin_zero {N : ℕ} {U : ℤ × ℤ} (hU : U ∈ boxFinset N) :
    blockOrigin N U 0 = U := by
  simp only [boxFinset, Finset.mem_product, Finset.mem_Icc] at hU
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hU
  have e1 : (0 - U.1 + N) / (2 * (N : ℤ) + 1) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have e2 : (0 - U.2 + N) / (2 * (N : ℤ) + 1) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp only [blockOrigin, Prod.fst_zero, Prod.snd_zero, e1, e2]
  simp

theorem s24_ae_shift_iff (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ)
    (hgood : ∀ᵐ ω ∂P, ∀ k : ℕ, 1 ≤ k → K0 ω ≤ k →
      IsGoodRay (Gm ω 0) ω 0 k (a0 ω) ∧ IsGoodRay (Gm ω 0) ω 0 k (b0 ω))
    (k : ℕ) (hk : 1 ≤ k) (α ε : ℝ) (N : ℕ) :
    ∀ᵐ ω ∂P, ∀ U w : ℤ × ℤ, U ∈ boxFinset N → w ∈ boxFinset N →
      (U + w ∈ hitSet M Gm a0 b0 K0 k α ε N ω U ↔
        (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N (latticeShift (U + w) ω) (-w)) := by
  have hmp : ∀ z : ℤ × ℤ, MeasurePreserving (latticeShift z) P P := hP.ergodic.1
  have hgoodAll : ∀ᵐ ω ∂P, ∀ v : ℤ × ℤ, ∀ k : ℕ, 1 ≤ k → K0 (latticeShift v ω) ≤ k →
      IsGoodRay (Gm (latticeShift v ω) 0) (latticeShift v ω) 0 k (a0 (latticeShift v ω)) ∧
        IsGoodRay (Gm (latticeShift v ω) 0) (latticeShift v ω) 0 k (b0 (latticeShift v ω)) :=
    ae_all_iff.2 fun v => (hmp v).quasiMeasurePreserving.ae hgood
  filter_upwards [hgoodAll, ae_cutMass_latticeShift_cross P hP M hM hGm] with ω hg hcr
  intro U w hU hw
  have hbU := s24_blockOrigin_zero hU
  have hnw : -w ∈ boxFinset N := by
    simp only [boxFinset, Finset.mem_product, Finset.mem_Icc] at hw ⊢
    simp only [Prod.fst_neg, Prod.snd_neg]
    omega
  have hbw := s24_blockOrigin_zero hnw
  have hcm : ∀ g : ℕ → ℤ × ℤ, g ∈ rays (latticeShift (U + w) ω) (g 0) →
      cellMass M (Gm ω 0) N ω U 0 (fun i => g i + (U + w)) =
        cellMass M (Gm (latticeShift (U + w) ω) 0) N (latticeShift (U + w) ω) (-w) 0 g := by
    intro g hg'
    unfold cellMass
    rw [hbU, hbw]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hcr (U + w) (-w + j) g hg').1
    rw [this]
    have e : -w + j + (U + w) = U + j := by abel
    rw [e]
  have hin : (U + w) ∈ cellBlock N U 0 ∧ (0 : ℤ × ℤ) ∈ cellBlock N (-w) 0 := by
    constructor
    · unfold cellBlock
      rw [hbU]
      exact Finset.mem_image.2 ⟨w, hw, rfl⟩
    · unfold cellBlock
      rw [hbw]
      exact Finset.mem_image.2 ⟨w, hw, by abel⟩
  simp only [hitSet, Finset.mem_filter, latticeShift_zero, add_zero]
  rw [iff_true_intro hin.1, iff_true_intro hin.2, true_and, true_and]
  refine and_congr_right fun hK => ?_
  obtain ⟨ga, gb⟩ := hg (U + w) k hk hK
  have hra : a0 (latticeShift (U + w) ω) ∈ rays (latticeShift (U + w) ω)
      (a0 (latticeShift (U + w) ω) 0) := by
    have := ga.1; rw [← this.1] at this; exact this
  have hrb : b0 (latticeShift (U + w) ω) ∈ rays (latticeShift (U + w) ω)
      (b0 (latticeShift (U + w) ω) 0) := by
    have := gb.1; rw [← this.1] at this; exact this
  rw [hcm _ hra, hcm _ hrb]

theorem s24_sum_indicator_eq {N : ℕ} {U : ℤ × ℤ} (hU : U ∈ boxFinset N) (H : Finset (ℤ × ℤ))
    (hH : H ⊆ cellBlock N U 0) :
    (∑ w ∈ boxFinset N, if U + w ∈ H then (1 : ℝ≥0∞) else 0) = (H.card : ℝ≥0∞) := by
  classical
  rw [Finset.sum_boole]
  congr 1
  have e : H = ((boxFinset N).filter fun w => U + w ∈ H).image (U + ·) := by
    ext v
    constructor
    · intro hv
      have := hH hv
      unfold cellBlock at this
      rw [s24_blockOrigin_zero hU] at this
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 this
      exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, hv⟩, rfl⟩
    · intro hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
      exact (Finset.mem_filter.1 hw).2
  conv_rhs => rw [e]
  rw [Finset.card_image_of_injective _ (fun a b h => add_left_cancel h)]

theorem s24_sum_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ)
    (ha0 : ∀ i, Measurable fun ω => a0 ω i) (hb0 : ∀ i, Measurable fun ω => b0 ω i)
    (hK0 : Measurable K0)
    (hgood : ∀ᵐ ω ∂P, ∀ k : ℕ, 1 ≤ k → K0 ω ≤ k →
      IsGoodRay (Gm ω 0) ω 0 k (a0 ω) ∧ IsGoodRay (Gm ω 0) ω 0 k (b0 ω))
    (hlt : ∀ᵐ ω ∂P, EndsLT (Gm ω 0) (a0 ω) (b0 ω))
    (k : ℕ) (hk : 1 ≤ k) (α ε : ℝ) (hε : 0 < ε) (N : ℕ) {U : ℤ × ℤ} (hU : U ∈ boxFinset N) :
    ∑ w ∈ boxFinset N, P {ω | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N ω (-w)} ≤
      ENNReal.ofReal (2 * ε * 4 ^ k * (boxFinset N).card) := by
  classical
  have hmp : ∀ z : ℤ × ℤ, MeasurePreserving (latticeShift z) P P := hP.ergodic.1
  have hEn : ∀ U' : ℤ × ℤ, NullMeasurableSet
      {ω | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N ω U'} P := fun U' =>
    ((s24_measurableSet_set M hM hGm.1.1 ha0 hb0 hK0 k α ε N U').nullMeasurableSet).congr
      (s24_ae_eq_set P hP M Gm a0 b0 K0 k α ε N U').symm
  have hshift := s24_ae_shift_iff P hP hGm M hM a0 b0 K0 hgood k hk α ε N
  have hae : ∀ w ∈ boxFinset N,
      (latticeShift (U + w) ⁻¹' {ω | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N ω (-w)}) =ᵐ[P]
        {ω | U + w ∈ hitSet M Gm a0 b0 K0 k α ε N ω U} := fun w hw => by
    filter_upwards [hshift] with ω h
    exact propext (h U w hU hw).symm
  have hAn : ∀ w ∈ boxFinset N, NullMeasurableSet
      {ω | U + w ∈ hitSet M Gm a0 b0 K0 k α ε N ω U} P := fun w hw =>
    ((hEn (-w)).preimage (hmp (U + w)).quasiMeasurePreserving).congr (hae w hw)
  have h1 : ∀ w ∈ boxFinset N, P {ω | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N ω (-w)} =
      ∫⁻ ω, ({ω | U + w ∈ hitSet M Gm a0 b0 K0 k α ε N ω U}.indicator (1 : Config → ℝ≥0∞)) ω ∂P :=
    fun w hw => by
      rw [lintegral_indicator_one₀ (hAn w hw), ← (hmp (U + w)).measure_preimage (hEn (-w)),
        measure_congr (hae w hw)]
  rw [Finset.sum_congr rfl h1, ← MeasureTheory.lintegral_finsetSum' (boxFinset N)
    (f := fun w ω => ({ω | U + w ∈ hitSet M Gm a0 b0 K0 k α ε N ω U}.indicator
      (1 : Config → ℝ≥0∞)) ω) (fun w hw => (aemeasurable_const.indicator₀ (hAn w hw)))]
  have hS23 := ae_card_hitSet_le P hP hGm M hM a0 b0 K0 hgood hlt k hk α ε hε N
  calc ∫⁻ ω, ∑ w ∈ boxFinset N, ({ω | U + w ∈ hitSet M Gm a0 b0 K0 k α ε N ω U}.indicator
        (1 : Config → ℝ≥0∞)) ω ∂P
      ≤ ∫⁻ _ω, ENNReal.ofReal (2 * ε * 4 ^ k * (boxFinset N).card) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hS23] with ω hω
        have := s24_sum_indicator_eq hU (hitSet M Gm a0 b0 K0 k α ε N ω U)
          (Finset.filter_subset _ _)
        calc _ = ∑ w ∈ boxFinset N, if U + w ∈ hitSet M Gm a0 b0 K0 k α ε N ω U
              then (1 : ℝ≥0∞) else 0 := by
              refine Finset.sum_congr rfl fun w _ => ?_
              by_cases h : U + w ∈ hitSet M Gm a0 b0 K0 k α ε N ω U <;> simp [h, Set.indicator]
          _ = _ := this
          _ ≤ _ := by
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (hω U hU)
    _ = _ := by simp

theorem prod_uniformBox_zero_mem_hitSet_le (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm r) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ)
    (ha0 : ∀ i, Measurable fun ω => a0 ω i) (hb0 : ∀ i, Measurable fun ω => b0 ω i)
    (hK0 : Measurable K0)
    (hgood : ∀ᵐ ω ∂P, ∀ k : ℕ, 1 ≤ k → K0 ω ≤ k →
      IsGoodRay (Gm ω 0) ω 0 k (a0 ω) ∧ IsGoodRay (Gm ω 0) ω 0 k (b0 ω))
    (hlt : ∀ᵐ ω ∂P, EndsLT (Gm ω 0) (a0 ω) (b0 ω))
    (k : ℕ) (hk : 1 ≤ k) (α ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    (P.prod (uniformBox N)) {p : Config × (ℤ × ℤ) | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N p.1 p.2}
      ≤ ENNReal.ofReal (2 * ε * 4 ^ k) := by
  classical
  have : SFinite (uniformBox N) := by unfold uniformBox; infer_instance
  have hmet := ae_isMetricConfig P hP
  have h0K : (0 : ℤ × ℤ) ∈ boxFinset N := by simp [boxFinset]
  have hneg : ∀ x : ℤ × ℤ, -x ∈ boxFinset N ↔ x ∈ boxFinset N := fun x => by
    simp only [boxFinset, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg, Prod.snd_neg]
    omega
  have hKpos : (0 : ℝ) < (boxFinset N).card := by
    exact_mod_cast Finset.card_pos.2 ⟨0, h0K⟩
  set S' : Set (Config × (ℤ × ℤ)) :=
    ⋃ U : ℤ × ℤ, s24Set M Gm a0 b0 K0 k α ε N U ×ˢ ({U} : Set (ℤ × ℤ)) with hS'def
  have hS' : MeasurableSet S' := MeasurableSet.iUnion fun U =>
    (s24_measurableSet_set M hM hGm.1.1 ha0 hb0 hK0 k α ε N U).prod (measurableSet_singleton U)
  have hsub : {p : Config × (ℤ × ℤ) | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N p.1 p.2} ≤ᵐ[
      P.prod (uniformBox N)] S' := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := uniformBox N)).ae hmet]
      with p hp hmem
    exact mem_iUnion.2 ⟨p.2, (s24_mem_iff hp M Gm a0 b0 K0 k α ε N p.2).1 hmem, rfl⟩
  refine (measure_mono_ae hsub).trans ?_
  rw [Measure.prod_apply_symm hS']
  have hpre : ∀ y : ℤ × ℤ, (fun x => (x, y)) ⁻¹' S' = s24Set M Gm a0 b0 K0 k α ε N y := by
    intro y; ext ω; simp [hS'def]
  simp only [hpre]
  have hg : ∀ y : ℤ × ℤ, P (s24Set M Gm a0 b0 K0 k α ε N y) =
      P {ω | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N ω y} := fun y =>
    (measure_congr (s24_ae_eq_set P hP M Gm a0 b0 K0 k α ε N y)).symm
  simp only [hg]
  have h2 : ∫⁻ y, P {ω | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N ω y} ∂(uniformBox N) =
      ((boxFinset N).card : ℝ≥0∞)⁻¹ * ∑ y ∈ boxFinset N,
        P {ω | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N ω y} := by
    unfold uniformBox
    rw [lintegral_smul_measure, lintegral_finsetSum_measure]
    simp [lintegral_dirac]
  rw [h2]
  have h3 : ∑ y ∈ boxFinset N, P {ω | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N ω y} =
      ∑ w ∈ boxFinset N, P {ω | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N ω (-w)} :=
    Finset.sum_nbij' (fun x => -x) (fun x => -x) (fun x hx => (hneg x).2 hx)
      (fun x hx => (hneg x).2 hx) (fun x _ => neg_neg x) (fun x _ => neg_neg x)
      (fun x _ => by simp)
  rw [h3]
  have h4 := s24_sum_le P hP hGm M hM a0 b0 K0 ha0 hb0 hK0 hgood hlt k hk α ε hε N h0K
  have hc : ((boxFinset N).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hKpos.ne'
  have hc' : ((boxFinset N).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ((boxFinset N).card : ℝ≥0∞)⁻¹ * ∑ w ∈ boxFinset N,
        P {ω | (0 : ℤ × ℤ) ∈ hitSet M Gm a0 b0 K0 k α ε N ω (-w)}
      ≤ ((boxFinset N).card : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * ε * 4 ^ k) *
          ((boxFinset N).card : ℝ≥0∞)) := by
        gcongr
        refine h4.trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal (2 * ε * 4 ^ k) := by
        rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel hc hc', one_mul]

end AhlbergHoffman.A2.PartD
