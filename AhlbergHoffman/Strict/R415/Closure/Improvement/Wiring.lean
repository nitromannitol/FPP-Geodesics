/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Transitions
public import AhlbergHoffman.Strict.R415.Closure.Improvement.LocalBridge

/-! # `H2`'s primary part and `H5` for the localized recipes

* `linkMoments_aligned`: `H2`'s `LinkMoments` for every field record whose `baseline`, `error`,
  `X` are the LOCALIZED recipes (`localBaseline`, `localError`, `localX`).
* `primaryEstimates_aligned`: `H5`'s `PrimaryEstimates` for the localized recipes. The slot link
  IS the record's `X`, so the agreement is definitional; the link tail is used at ONE cap
  `K_link`.

**Localization.** The estimates for the primary slot and the transitions are stated for the
current fields (`baseline`, `error`, `transition`, `phasedX`), which are local only up to null
sets. The record carries the localized fields, which are exactly local (`Localized.lean`). Every
moment, integrability and probability statement transfers through the almost-sure equality of the
localized and current fields (`ae_local_eq`); measurability of the localized fields is a separate
statement (it does not transfer through null sets).

**Row-equivariant gauge.** The record's link field is `localX` (the row-equivariant
`phasedX` with every environment read on the link box). Integrability of the normalized negative
part and its structural mean `CN` are consumed in their form for `localX`.
The two forms are equivalent through the almost-sure equality of `localX` and `phasedX`
(`ae_localX_eq`). The matched-cap mean is the conclusion of `Integrator.matchedCap_of_parts`
(`H1`–`H4`) for the record's `X = localX`.

The structural constants are produced first (`∃ … , ∀ S I`), so the joint schedule can take
the schedule's `C₁, C₀, Kδ` above them before any request.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Improvement

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- `Fields.Z` of a localized record is the localized primary minimum, in every slot. -/
theorem Z_eq_localPrimaryMinimum {S : Schedule μ} (I : Run P p S) (v : Fields I)
    (hb : v.baseline = localBaseline hPF hp hMoment hμ I)
    (he : v.error = localError hPF hp hMoment hμ I) (hX : v.X = localX hPF hp hMoment hμ I)
    (hl : v.primaryLink = Links.primaryLink I) (o : Fin 2) (i : ℤ) :
    v.Z o i = localPrimaryMinimum hPF hp hMoment hμ I o i := by
  funext ω
  simp only [Fields.Z, hb, he, hX, hl, localPrimaryMinimum]

/-- **`H2`'s primary part for the localized recipes.** From the
baseline moment `baseline_bound` transferred by the almost-sure equality, the measurability of the
localized fields, and the integrability and structural mean `CN` of the negative part of the
localized links, with the numeric moment budget. -/
theorem linkMoments_aligned : ∃ CB : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
    Side I → ∀ (v : Fields I), v.baseline = localBaseline hPF hp hMoment hμ I →
      v.error = localError hPF hp hMoment hμ I → v.X = localX hPF hp hMoment hμ I →
      CB.at I ≤ I.constants.C₀ → ∀ {CN : ℝ},
      (∀ a, Integrable (fun ω => max (-(localX hPF hp hMoment hμ I a 0 ω / I.β)) 0) (I.Q F)) →
      (∀ a, (∫ ω, max (-(localX hPF hp hMoment hμ I a 0 ω / I.β)) 0 ∂I.Q F) ≤ CN) →
      (I.plan.links : ℝ) * CN + 2 * I.constants.C₀ ≤ I.plan.A →
      LinkMoments (F := F) v := by
  obtain ⟨CB, hCB⟩ := baseline_bound hPF hp hMoment hμ (F := F)
  refine ⟨CB, fun S I hI v hb he hX hc CN hXn' hneg hA => ?_⟩
  have hXm : ∀ a, Measurable (v.X a 0) := fun a => by
    rw [hX]
    exact (measurable_localFields hPF hp hMoment hμ (F := F) S I 0 0).2.2.2.2.2.2 a
  have hXn : ∀ a, Integrable (fun ω => max (-(v.X a 0 ω / I.β)) 0) (I.Q F) := fun a => by
    rw [hX]
    exact hXn' a
  have hXmean : ∀ a, (∫ ω, max (-(v.X a 0 ω / I.β)) 0 ∂I.Q F) ≤ CN := fun a => by
    rw [hX]
    exact hneg a
  have hbm : ∀ o, Measurable (v.baseline o 0) := fun o => by
    rw [hb]
    exact (measurable_localFields hPF hp hMoment hμ (F := F) S I o 0).1
  have hem : ∀ o, Measurable (v.error o 0) := fun o => by
    rw [he]
    exact (measurable_localFields hPF hp hMoment hμ (F := F) S I o 0).2.1
  have hbi : ∀ o, Integrable (v.baseline o 0) (I.Q F) := fun o => by
    rw [hb]
    exact (hCB S I hI o 0).1.congr (ae_localBaseline_eq hPF hp hMoment hμ S I hI o 0).symm
  have hbmean : ∀ o, (∫ ω, max (v.baseline o 0 ω) 0 ∂I.Q F) ≤ I.constants.C₀ := fun o => by
    have h := hCB S I hI o 0
    have hae : (fun ω => max (localBaseline hPF hp hMoment hμ I o 0 ω) 0) =ᵐ[I.Q F]
        fun ω => max (baseline hPF hp hMoment hμ I o 0 ω) 0 :=
      (ae_localBaseline_eq hPF hp hMoment hμ S I hI o 0).mono fun ω h => by simp only [h]
    rw [hb, integral_congr_ae hae]
    refine (integral_mono (h.1.sup (integrable_const 0)) h.1.abs
      (fun ω => max_le (le_abs_self _) (abs_nonneg _))).trans (h.2.trans hc)
  exact Recipes.Integrator.linkMoments_of_bounds I v CN hXm hXn hXmean hbm hem hbi hbmean hA

/-- **`H5` for the localized recipes.** Every clause of
`PrimaryEstimates` from the estimates for the primary slot and the transition costs transferred by
the almost-sure equality, the matched-cap
mean of the record's `X = localX` at one cap `M ≥ K_link` (first component of `P7.MatchedCap`),
the integrability and mean of the normalized negative link part (as in
`linkMoments_aligned`; the link tail needs both), and the numeric test cap. `LabelComparisons` is
not needed: the estimates obtain it from `Side.local_side` through the proved
`LocalComparison.localComparisonInputs`. -/
theorem primaryEstimates_aligned : ∃ C₁ C₀ CR CL : StructuralConstant μ,
    ∀ (S : Schedule μ) (I : Run P p S), Side I → ∀ (v : Fields I),
      v.baseline = localBaseline hPF hp hMoment hμ I → v.error = localError hPF hp hMoment hμ I →
      v.transition = localTransition hPF hp hMoment hμ I → v.X = localX hPF hp hMoment hμ I →
      v.primaryLink = Links.primaryLink I →
      C₁.at I ≤ I.constants.C₁ → C₀.at I ≤ I.constants.C₀ →
      ∀ {CN CX M : ℝ}, 0 < CX → 0 < I.plan.δ →
        (∀ a, Integrable (fun ω => max (-(localX hPF hp hMoment hμ I a 0 ω / I.β)) 0) (I.Q F)) →
        (∀ a, (∫ ω, max (-(localX hPF hp hMoment hμ I a 0 ω / I.β)) 0 ∂I.Q F) ≤ CN) →
        linkCap I CX ≤ M →
        (∀ o, (∫ ω, max (-M) (min (localX hPF hp hMoment hμ I (Links.primaryLink I o) 0 ω / I.β) M)
          ∂I.Q F) ≤ I.plan.ζ) →
        I.plan.ζ + CN ≤ CX →
        62 * linkCap I CX + 4 * max (CR.at I) 1 / I.plan.δ ≤ I.plan.Kδ →
        4 * max (CL.at I) 1 / I.plan.δ ≤ I.plan.Kδ →
        PrimaryEstimates (F := F) v := by
  obtain ⟨C₁, hC₁⟩ := error_bound hPF hp hMoment hμ (F := F)
  obtain ⟨C₀, hC₀⟩ := primaryMinimum_bound hPF hp hMoment hμ (F := F)
  obtain ⟨CR, hCR⟩ := transitionRest_bound hPF hp hMoment hμ (F := F)
  obtain ⟨CL, hCL⟩ := transitionLower_bound hPF hp hMoment hμ (F := F)
  refine ⟨C₁, C₀, CR, CL, ?_⟩
  intro S I hI v hb he ht hX hl hc₁ hc₀ CN CX M hCX hδ hint hneg hM hclip hsum hcap hcapL
  have hZ : ∀ o i, v.Z o i = localPrimaryMinimum hPF hp hMoment hμ I o i :=
    Z_eq_localPrimaryMinimum hPF hp hMoment hμ I v hb he hX hl
  have hs : (0 : ℝ) ≤ (I.request.s : ℝ) := by exact_mod_cast I.request.hs.le
  have hZi (o : Fin 2) (i : ℤ) : Integrable (v.Z o i) (I.Q F) := by
    rw [hZ]
    exact (hC₀ S I hI o i).1.congr (ae_localPrimaryMinimum_eq hPF hp hMoment hμ S I hI o i).symm
  have hZabs (o : Fin 2) : (∫ ω, |v.Z o 0 ω| ∂I.Q F) ≤ I.constants.C₀ := by
    have hae : (fun ω => |localPrimaryMinimum hPF hp hMoment hμ I o 0 ω|) =ᵐ[I.Q F]
        fun ω => |primaryMinimum hPF hp hMoment hμ I o 0 ω| :=
      (ae_localPrimaryMinimum_eq hPF hp hMoment hμ S I hI o 0).mono fun ω h => by simp only [h]
    rw [hZ, integral_congr_ae hae]
    exact (hC₀ S I hI o 0).2.trans hc₀
  have hintP : ∀ a, Integrable (fun ω => max (-(phasedX hPF hp hMoment hμ I a 0 ω / I.β)) 0)
      (I.Q F) := fun a =>
    (hint a).congr ((ae_localX_eq hPF hp hMoment hμ S I hI a 0).mono fun ω h => by simp only [h])
  have hnegP : ∀ a, (∫ ω, max (-(phasedX hPF hp hMoment hμ I a 0 ω / I.β)) 0 ∂I.Q F) ≤ CN :=
    fun a => by
      refine (integral_congr_ae ?_).trans_le (hneg a)
      exact (ae_localX_eq hPF hp hMoment hμ S I hI a 0).mono fun ω h => by simp only [h]
  have hclipP (o : Fin 2) : (∫ ω, max (-M)
      (min (phasedX hPF hp hMoment hμ I (Links.primaryLink I o) 0 ω / I.β) M) ∂I.Q F) ≤
        I.plan.ζ := by
    refine (integral_congr_ae ?_).trans_le (hclip o)
    exact (ae_localX_eq hPF hp hMoment hμ S I hI (Links.primaryLink I o) 0).mono fun ω h => by
      simp only [h]
  refine ⟨fun o => ?_, fun o => ?_, fun o => ?_, hZi, fun o => ?_, hZabs,
    fun o side i => ?_⟩
  · rw [hb]
    exact (measurable_localFields hPF hp hMoment hμ (F := F) S I o 0).1.aestronglyMeasurable
  · rw [he]
    exact (hC₁ S I hI o 0).1.congr (ae_localError_eq hPF hp hMoment hμ S I hI o 0).symm
  · have hae : (fun ω => |localError hPF hp hMoment hμ I o 0 ω|) =ᵐ[I.Q F]
        fun ω => |error hPF hp hMoment hμ I o 0 ω| :=
      (ae_localError_eq hPF hp hMoment hμ S I hI o 0).mono fun ω h => by simp only [h]
    rw [he, integral_congr_ae hae]
    exact (hC₁ S I hI o 0).2.trans (mul_le_mul_of_nonneg_right hc₁ hs)
  · unfold Fields.positivePrimary
    exact (integral_mono ((hZi o 0).sup (integrable_const 0)) (hZi o 0).abs
      (fun ω => max_le (le_abs_self _) (abs_nonneg _))).trans (hZabs o)
  · unfold Fields.test
    rw [ht]
    have hset : {ω | |localTransition hPF hp hMoment hμ I o side i ω| ≤ I.plan.Kδ} =ᵐ[I.Q F]
        {ω | |transition hPF hp hMoment hμ I o side i ω| ≤ I.plan.Kδ} :=
      Filter.eventuallyEqSet_iff.mpr
        ((ae_localTransition_eq hPF hp hMoment hμ S I hI o side i).mono fun ω h => by
          simp only [Set.mem_ofPred_eq, h])
    rw [measure_congr (Filter.EventuallyEqSet.compl hset)]
    have hR := hCR S I hI o side i
    have hL := hCL S I hI o side i
    refine failedTest_le hPF hp hMoment hμ S I o side i (CR := max (CR.at I) 1)
      (CL := max (CL.at I) 1) hCX hδ
      (fun t => transitionLink_tail hPF hp hMoment hμ S I hI o side i t hCX hδ hintP hnegP hM
        (hclipP o) hsum) ⟨hR.1, hR.2.trans ?_⟩ ⟨hL.1, hL.2.trans (le_max_left _ _)⟩
      (lt_of_lt_of_le one_pos (le_max_right _ _)) (lt_of_lt_of_le one_pos (le_max_right _ _))
      hcap hcapL
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) I.β_pos.le

end AhlbergHoffman.Strict.R415.Closure.Improvement
