/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.BinBoundAux3
public import AhlbergHoffman.R418.Shield.Energy

/-!
# Helpers for the expected edge–label multiplicity: resampling one edge

`Y = replace {e} ω ξ` has law `P`, and the weight `ω e` is independent of `Y` under `P ⊗ P`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

open R418.Shield in
theorem measure_inter_replace {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (e0 : Edge) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    ((P.prod P).restrict {p : Config × Config | p.1 e0 ∈ s}).map
        (fun p : Config × Config => replace {e0} p.1 p.2) = F s • P := by
  classical
  have hPi := eq_infinitePi_of_iid hP
  have hlaw : P {ω : Config | ω e0 ∈ s} = F s := by
    have := (hP.2 e0).map_eq
    rw [← this, Measure.map_apply (measurable_pi_apply e0) hs]; rfl
  have hPprob : IsProbabilityMeasure P := by rw [hPi]; infer_instance
  have hmeas : MeasurableSet {p : Config × Config | p.1 e0 ∈ s} :=
    (measurable_pi_apply e0 |>.comp measurable_fst) hs
  by_cases hF0 : F s = 0
  · rw [hF0, zero_smul]
    have : (P.prod P) {p : Config × Config | p.1 e0 ∈ s} = 0 := by
      have : {p : Config × Config | p.1 e0 ∈ s} = {ω : Config | ω e0 ∈ s} ×ˢ univ := by
        ext p; simp
      rw [this, Measure.prod_prod, hlaw, hF0, zero_mul]
    rw [Measure.restrict_eq_zero.2 this, Measure.map_zero]
  · have hFfin : F s ≠ ⊤ := measure_ne_top F s
    set μ1 := ((P.prod P).restrict {p : Config × Config | p.1 e0 ∈ s}).map
        (fun p : Config × Config => replace {e0} p.1 p.2) with hμ1
    have key : (F s)⁻¹ • μ1 = P := by
      rw [hPi]
      refine Measure.eq_infinitePi _ fun s' t' ht' => ?_
      rw [Measure.smul_apply, hμ1, Measure.map_apply (measurable_replace {e0}) (.pi s'.countable_toSet fun i _ => ht' i),
        Measure.restrict_apply ((measurable_replace {e0}) (.pi s'.countable_toSet fun i _ => ht' i))]
      have e : (fun p : Config × Config => replace {e0} p.1 p.2) ⁻¹' Set.pi (↑s') t' ∩
          {p : Config × Config | p.1 e0 ∈ s} =
          ((Set.pi (↑(insert e0 (s'.filter (· ≠ e0)))) (fun i => if i = e0 then s else t' i)) ×ˢ
            Set.pi (↑(s'.filter (· = e0))) t') := by
        ext ⟨ω, ξ⟩
        simp only [mem_inter_iff, mem_preimage, Set.mem_pi, Finset.coe_filter, Finset.coe_insert,
          mem_insert_iff, mem_ofPred_eq, mem_prod, replace, Finset.mem_singleton, Finset.mem_coe]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun i hi => ?_, fun i ⟨hi, hie⟩ => ?_⟩
          · rcases hi with rfl | ⟨hi, hne⟩
            · simpa using h2
            · have := h1 i hi; simpa [hne] using this
          · have := h1 i hi; subst hie; simpa using this
        · rintro ⟨h1, h2⟩
          refine ⟨fun i hi => ?_, by simpa using h1 e0 (Or.inl rfl)⟩
          by_cases hie : i = e0
          · subst hie; simpa using h2 i ⟨hi, rfl⟩
          · simpa [hie] using h1 i (Or.inr ⟨hi, hie⟩)
      rw [e, Measure.prod_prod, hPi, Measure.infinitePi_pi _ (fun i _ => by split_ifs <;> first | exact hs | exact ht' i),
        Measure.infinitePi_pi _ (fun i _ => ht' i)]
      have hsplit : ∏ i ∈ s', F (t' i) = (∏ i ∈ s'.filter (· ≠ e0), F (t' i)) *
          ∏ i ∈ s'.filter (· = e0), F (t' i) := by
        rw [← Finset.prod_filter_mul_prod_filter_not s' (· = e0)]
        rw [mul_comm]
      have hins : ∏ i ∈ insert e0 (s'.filter (· ≠ e0)), F (if i = e0 then s else t' i) =
          F s * ∏ i ∈ s'.filter (· ≠ e0), F (t' i) := by
        rw [Finset.prod_insert (by simp)]
        simp only [ite_true]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have : i ≠ e0 := (Finset.mem_filter.1 hi).2
        simp [this]
      rw [hins, smul_eq_mul, hsplit, mul_assoc, ← mul_assoc (F s)⁻¹, ENNReal.inv_mul_cancel hF0 hFfin, one_mul]
    have := congrArg (fun m => F s • m) key
    simp only [smul_smul, ENNReal.mul_inv_cancel hF0 hFfin, one_smul] at this
    rw [this]

open R418.Shield in
theorem measure_inter_replace_preimage {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (e0 : Edge) {s : Set ℝ≥0} (hs : MeasurableSet s)
    {B : Set Config} (hB : NullMeasurableSet B P) :
    (P.prod P) ({p : Config × Config | p.1 e0 ∈ s} ∩
      (fun p : Config × Config => replace {e0} p.1 p.2) ⁻¹' B) = F s * P B := by
  have hmeas : MeasurableSet {p : Config × Config | p.1 e0 ∈ s} :=
    (measurable_pi_apply e0 |>.comp measurable_fst) hs
  have key : ∀ C : Set Config, MeasurableSet C → (P.prod P) ({p : Config × Config | p.1 e0 ∈ s} ∩
      (fun p : Config × Config => replace {e0} p.1 p.2) ⁻¹' C) = F s * P C := by
    intro C hC
    have := congrArg (fun m : Measure Config => m C) (measure_inter_replace hP e0 hs)
    simp only [Measure.smul_apply, smul_eq_mul] at this
    rw [Measure.map_apply (measurable_replace {e0}) hC, Measure.restrict_apply
      ((measurable_replace {e0}) hC), inter_comm] at this
    exact this
  obtain ⟨B1, hB1s, hB1m, hB1e⟩ := hB.exists_measurable_subset_ae_eq
  obtain ⟨B2, hB2s, hB2m, hB2e⟩ := hB.exists_measurable_superset_ae_eq
  refine le_antisymm ?_ ?_
  · calc _ ≤ (P.prod P) ({p : Config × Config | p.1 e0 ∈ s} ∩
          (fun p : Config × Config => replace {e0} p.1 p.2) ⁻¹' B2) :=
          measure_mono (inter_subset_inter_right _ (preimage_mono hB2s))
      _ = F s * P B2 := key B2 hB2m
      _ = F s * P B := by rw [measure_congr hB2e]
  · calc F s * P B = F s * P B1 := by rw [measure_congr hB1e]
      _ = _ := (key B1 hB1m).symm
      _ ≤ _ := measure_mono (inter_subset_inter_right _ (preimage_mono hB1s))

end AhlbergHoffman.Bigeo.Part2
