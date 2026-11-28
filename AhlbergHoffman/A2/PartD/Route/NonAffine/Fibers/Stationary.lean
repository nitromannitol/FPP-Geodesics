/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.R418.Basic.Extension
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Disintegration over an invariant label independent of the environment

Uniqueness of conditional distributions preserves every lattice translation and the
prescribed environment marginal. The conditional distribution of the label itself
places every fiber on its defining level set.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace AhlbergHoffman.A2.PartD

theorem exists_stationary_fibers {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {P : Measure Config} [IsProbabilityMeasure P] {Q : Measure X} [IsProbabilityMeasure Q]
    {τ : ℤ × ℤ → X → X} {π : X → Config} (hE : R418.IsStationaryExtension P Q τ π)
    {Ψ : X → ℝ} (hΨm : Measurable Ψ) (hΨinv : ∀ z, (fun x => Ψ (τ z x)) =ᵐ[Q] Ψ)
    (hind : ∀ (A : Set Config) (B : Set ℝ), MeasurableSet A → MeasurableSet B →
      Q (π ⁻¹' A ∩ Ψ ⁻¹' B) = P A * Q (Ψ ⁻¹' B)) :
    ∃ κ : ProbabilityTheory.Kernel ℝ X, ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ s : Set X, MeasurableSet s → Q s = ∫⁻ t, κ t s ∂(Q.map Ψ)) ∧
      ∀ᵐ t ∂(Q.map Ψ), R418.IsStationaryExtension P (κ t) τ π ∧ ∀ᵐ x ∂(κ t), Ψ x = t := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure Q
  let κ := condDistrib id Ψ Q
  have hdis : κ ∘ₘ (Q.map Ψ) = Q := by
    simpa only [Measure.map_id] using condDistrib_comp_map hΨm.aemeasurable aemeasurable_id
  have hact : ∀ z, ∀ᵐ t ∂(Q.map Ψ), (κ t).map (τ z) = κ t := by
    intro z
    have hm := hE.measurable_act z
    have hjoint : Q.map (fun x => (Ψ x, τ z x)) = Q.map (fun x => (Ψ x, x)) := by
      calc
        Q.map (fun x => (Ψ x, τ z x)) = Q.map (fun x => (Ψ (τ z x), τ z x)) := by
          apply Measure.map_congr
          filter_upwards [hΨinv z] with x hx using congrArg (fun t => (t, τ z x)) hx.symm
        _ = (Q.map (τ z)).map (fun x => (Ψ x, x)) :=
          (Measure.map_map (hΨm.prodMk measurable_id) hm).symm
        _ = Q.map (fun x => (Ψ x, x)) := by rw [(hE.measurePreserving_act z).map_eq]
    have huniq : condDistrib (τ z) Ψ Q =ᵐ[Q.map Ψ] κ :=
      condDistrib_ae_eq_of_measure_eq_compProd hΨm.aemeasurable hm.aemeasurable
        (hjoint.trans (compProd_map_condDistrib (μ := Q) (Y := id) hΨm.aemeasurable aemeasurable_id).symm)
    have hcomp := condDistrib_comp (μ := Q) (Y := id) hΨm.aemeasurable aemeasurable_id hm
    filter_upwards [huniq, hcomp] with t hu hc
    rw [← Kernel.map_apply κ hm, ← hc]
    exact hu
  have hjoint : Q.map (fun x => (Ψ x, π x)) = (Q.map Ψ).prod P := by
    apply Measure.ext_prod
    intro B A hB hA
    rw [Measure.map_apply (hΨm.prodMk hE.measurable_factor) (hB.prod hA),
      Measure.prod_prod, Measure.map_apply hΨm hB]
    change Q (Ψ ⁻¹' B ∩ π ⁻¹' A) = Q (Ψ ⁻¹' B) * P A
    rw [inter_comm, hind A B hA hB, mul_comm]
  have hfac : ∀ᵐ t ∂(Q.map Ψ), (κ t).map π = P := by
    have huniq : condDistrib π Ψ Q =ᵐ[Q.map Ψ] Kernel.const ℝ P :=
      condDistrib_ae_eq_of_measure_eq_compProd hΨm.aemeasurable hE.measurable_factor.aemeasurable
        (hjoint.trans Measure.compProd_const.symm)
    have hcomp := condDistrib_comp (μ := Q) (Y := id) hΨm.aemeasurable aemeasurable_id hE.measurable_factor
    filter_upwards [huniq, hcomp] with t hu hc
    rw [← Kernel.map_apply κ hE.measurable_factor, ← hc]
    simpa only [Function.comp_id, Kernel.const_apply] using hu
  have hlevel : ∀ᵐ t ∂(Q.map Ψ), ∀ᵐ x ∂(κ t), Ψ x = t := by
    have hcomp := condDistrib_comp (μ := Q) (Y := id) hΨm.aemeasurable aemeasurable_id hΨm
    have hself := condDistrib_self (μ := Q) hΨm.aemeasurable
    filter_upwards [hcomp, hself] with t hc hs
    have hmap : (κ t).map Ψ = Measure.dirac t := by
      rw [← Kernel.map_apply κ hΨm, ← hc]
      simpa only [Function.comp_id, Kernel.id_apply] using hs
    apply (mem_ae_iff_prob_eq_one (measurableSet_eq_fun hΨm measurable_const)).2
    have hv := congrArg (fun μ : Measure ℝ => μ {t}) hmap
    simpa only [Measure.map_apply hΨm (measurableSet_singleton t),
      Measure.dirac_apply_of_mem (mem_singleton t), Set.preimage, Set.mem_singleton_iff] using hv
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · intro s hs
    calc
      Q s = (κ ∘ₘ (Q.map Ψ)) s := congrArg (fun μ : Measure X => μ s) hdis.symm
      _ = ∫⁻ t, κ t s ∂(Q.map Ψ) := Measure.bind_apply hs κ.aemeasurable
  · filter_upwards [ae_all_iff.2 hact, hfac, hlevel] with t ha hf hl
    refine ⟨⟨fun z => ⟨hE.measurable_act z, ha z⟩, hE.act_zero, hE.act_add,
      ⟨hE.measurable_factor, hf⟩, hE.factor_act⟩, hl⟩

end AhlbergHoffman.A2.PartD
