/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.MarkExtensionAuxMeasure
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.PartD.Route.InvariantEvents

/-!
# Helper lemmas for `exists_markExtension_of_endCollection`: the stationary extension and the assembled statement

Part III, Section 4.1. The measure `markExtQ P H m` has `Prod.fst`-marginal `P`, the mark
action `markExtTau` preserves it, and together they give the stationary extension of the statement of
`exists_markExtension_of_endCollection` (`markExt_main`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.Prescribed

variable {H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ} {m : ℕ} {E : Set Config}

/-- The action of `z` on `Config × Fin m`: shift the configuration and permute the marks. -/
noncomputable def markExtTau (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (E : Set Config) {m : ℕ}
    (z : ℤ × ℤ) (w : Config × Fin m) : Config × Fin m :=
  (latticeShift z w.1, markExtSigma H E z w)

theorem markExtQ_map_fst (P : Measure Config) (hH : ∀ i, Measurable (H i))
    (hNm : ∀ᵐ ω ∂P, 0 < markExtN H ω ∧ markExtN H ω ≤ m) :
    (markExtQ P H m).map Prod.fst = P := by
  classical
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply measurable_fst hS, markExtQ_apply P hH (measurable_fst hS)]
  calc ∫⁻ ω, markExtPhi H (Prod.fst ⁻¹' S : Set (Config × Fin m)) ω ∂P
      = ∫⁻ ω, S.indicator 1 ω ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hNm] with ω ⟨h0, hm⟩
        unfold markExtPhi
        by_cases hω : ω ∈ S
        · simp only [mem_preimage, hω, ite_true, markExtWeight_sum h0 hm, indicator_of_mem,
            Pi.one_apply]
        · simp [hω]
    _ = P S := lintegral_indicator_one hS

theorem markExtTau_measurePreserving (P : Measure Config) (hH : ∀ i, Measurable (H i))
    (hEm : MeasurableSet E) (hE0 : P Eᶜ = 0) (hgood : ∀ ω ∈ E, markExtGood H m ω)
    (hinv : ∀ z : ℤ × ℤ, latticeShift z ⁻¹' E = E) (hP : IsTranslationInvariant P) (z : ℤ × ℤ) :
    MeasurePreserving (markExtTau H E z : Config × Fin m → Config × Fin m)
      (markExtQ P H m) (markExtQ P H m) := by
  classical
  have hmeas : Measurable (markExtTau H E z : Config × Fin m → Config × Fin m) :=
    ((measurable_latticeShift z).comp measurable_fst).prodMk (markExt_measurable_sigma hH hEm z)
  refine ⟨hmeas, Measure.ext fun T hT => ?_⟩
  rw [Measure.map_apply hmeas hT, markExtQ_apply P hH (hmeas hT), markExtQ_apply P hH hT,
    ← (hP z).lintegral_comp (markExt_measurable_phi hH hT)]
  refine lintegral_congr_ae ?_
  filter_upwards [mem_ae_iff.2 hE0] with ω hω
  unfold markExtPhi
  have hbij : Function.Bijective fun j : Fin m => markExtSigma H E z (ω, j) :=
    Finite.injective_iff_bijective.1 (markExtSigma_injective hgood hinv hω z)
  rw [← hbij.sum_comp (fun j' => if (latticeShift z ω, j') ∈ T then
    markExtWeight H j' (latticeShift z ω) else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlt := markExtSigma_lt_iff hgood hinv hω z j
  have hw : markExtWeight H j ω = markExtWeight H (markExtSigma H E z (ω, j)) (latticeShift z ω) := by
    unfold markExtWeight
    rw [markExtN_shift hgood hinv hω z] at hlt ⊢
    simp only [hlt]
  by_cases hmem : (latticeShift z ω, markExtSigma H E z (ω, j)) ∈ T
  · have : (ω, j) ∈ (markExtTau H E z : Config × Fin m → Config × Fin m) ⁻¹' T := hmem
    simp only [this, hmem, ite_true, hw]
  · have : (ω, j) ∉ (markExtTau H E z : Config × Fin m → Config × Fin m) ⁻¹' T := hmem
    simp only [this, hmem, ite_false]

theorem markExt_main (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHB : IsEndCollection P H B) (m : ℕ)
    (hm : ∀ᵐ ω ∂P, ∀ s : Finset ℕ,
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Coalesce (H i ω 0) (H j ω 0)) → s.card ≤ m) :
    ∃ (N : Config → ℕ) (e : Config × Fin m → ℕ) (Q : Measure (Config × Fin m))
      (τ : ℤ × ℤ → Config × Fin m → Config × Fin m),
      R418.IsStationaryExtension P Q τ Prod.fst ∧ Measurable e ∧
      (∀ᵐ w ∂Q, ∀ (z x : ℤ × ℤ) (k : ℕ), H (e (τ z w)) (τ z w).1 x k = H (e w) w.1 (x + z) k - z) ∧
      (∀ S : Set (Config × Fin m), MeasurableSet S → (∀ᵐ w ∂Q, w ∈ S) →
        ∀ᵐ ω ∂P, ∀ j : Fin m, (j : ℕ) < N ω → (ω, j) ∈ S) ∧
      ∀ᵐ ω ∂P, ∀ i : ℕ, ∃ j : Fin m, (j : ℕ) < N ω ∧
        Coalesce (H i ω 0) (H (e (ω, j)) ω 0) := by
  classical
  have hH : ∀ i, Measurable (H i) := hHB.1
  have hgoodae : ∀ᵐ ω ∂P, markExtGood H m ω := by
    filter_upwards [ae_isMetricConfig P hP, hHB.2.2.1, hm, hHB.2.2.2.1] with ω h1 h2 h3 h4
    exact ⟨h1, fun i => (h2 i).1, h3, h4⟩
  obtain ⟨E, hEm, hE0, hEinv, hEgood⟩ :=
    PartD.exists_invariant_measurableSet_of_ae hP.ergodic.1 hgoodae
  have hEae : E ∈ ae P := mem_ae_iff.2 hE0
  have hNm : ∀ᵐ ω ∂P, 0 < markExtN H ω ∧ markExtN H ω ≤ m := by
    filter_upwards [hEae] with ω hω
    have h := (hEgood ω hω).2.2.1
    exact ⟨markExtN_pos h, markExtN_le h⟩
  have hfst : (markExtQ P H m).map Prod.fst = P := markExtQ_map_fst P hH hNm
  have hsupp : ∀ᵐ w ∂(markExtQ P H m), w.1 ∈ E ∧ (w.2 : ℕ) < markExtN H w.1 := by
    rw [ae_iff]
    have hlt : MeasurableSet {w : Config × Fin m | (w.2 : ℕ) < markExtN H w.1} :=
      markExt_measurableSet_prod fun j => measurableSet_lt measurable_const (markExt_measurable_N hH)
    have hT : MeasurableSet {w : Config × Fin m | ¬ (w.1 ∈ E ∧ (w.2 : ℕ) < markExtN H w.1)} :=
      ((measurable_fst hEm).inter hlt).compl
    refine (markExtQ_eq_zero_iff P hH hT).2 ?_
    filter_upwards [hEae] with ω hω j hj
    simp [hω, hj]
  have hext : R418.IsStationaryExtension P (markExtQ P H m) (markExtTau H E) Prod.fst := by
    refine ⟨fun z => markExtTau_measurePreserving P hH hEm hE0 hEgood hEinv hP.ergodic.1 z,
      fun w => ?_, fun z w ω => ?_, ⟨measurable_fst, hfst⟩, fun z w => ?_⟩
    · exact Prod.ext (latticeShift_zero w.1) (markExtSigma_zero hEgood w)
    · obtain ⟨ω, j⟩ := ω
      refine Prod.ext ?_ (markExtSigma_add hEgood hEinv z w ω j)
      show latticeShift (z + w) ω = latticeShift z (latticeShift w ω)
      rw [latticeShift_latticeShift, add_comm]
    · exact congrFun (latticeShift_eq_shift z) w.1
  refine ⟨markExtN H, fun w => markExtSel H w.1 w.2, markExtQ P H m, markExtTau H E, hext,
    markExt_measurable_selW hH, ?_, ?_, ?_⟩
  · filter_upwards [hsupp] with w hw
    obtain ⟨ω, j⟩ := w
    intro z x k
    exact (markExtSigma_match hEgood hEinv hw.1 z hw.2).2.2 x k
  · intro S hS hae
    have hSc : markExtQ P H m Sᶜ = 0 := by
      have : ∀ᵐ w ∂(markExtQ P H m), w ∈ S := hae
      rw [ae_iff] at this
      exact this
    have := (markExtQ_eq_zero_iff P hH hS.compl).1 hSc
    filter_upwards [this] with ω hω j hj
    exact not_not.1 (hω j hj)
  · filter_upwards [hEae] with ω hω i
    have hm' := (hEgood ω hω).2.2.1
    obtain ⟨f, hf, hcf⟩ := markExt_exists_first_coalesce (H := H) ω i
    have hreal : markExtReal H ω (markExtRank H ω f) := ⟨f, hf, rfl⟩
    have hlt := (markExtReal_iff_lt_N hm' _).1 hreal
    have hltm : markExtRank H ω f < m := lt_of_lt_of_le hlt (markExtN_le hm')
    refine ⟨⟨markExtRank H ω f, hltm⟩, hlt, ?_⟩
    show Coalesce (H i ω 0) (H (markExtSel H ω (markExtRank H ω f)) ω 0)
    rw [markExtSel_eq_of_first hf rfl]
    exact markExt_coalesce_symm hcf

end AhlbergHoffman.A2.Prescribed
