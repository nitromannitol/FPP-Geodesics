/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Deterministic

/-!
# Conditional laws under measure-preserving actions

Disintegration commutes almost surely with invertible changes of the conditioning
variable. Consequently a covariant conditional draw gives a stationary extension.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace AhlbergHoffman.A2.PartA

theorem map_compProd_fst {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [SFinite μ] (κ : Kernel β γ)
    [IsSFiniteKernel κ] {f : α → β} (hf : Measurable f) :
    (μ ⊗ₘ κ.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (hf.prodMap measurable_id) hs,
    Measure.compProd_apply ((hf.prodMap measurable_id) hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

theorem condDistrib_comp_equiv {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {μ : Measure α} [IsFiniteMeasure μ] {X : α → β} {Y : α → γ}
    (hX : Measurable X) (hY : Measurable Y) (e : β ≃ᵐ β) :
    ∀ᵐ w ∂μ, condDistrib Y (e ∘ X) μ (e (X w)) = condDistrib Y X μ (X w) := by
  let κ := condDistrib Y X μ
  have hcomap : (κ.comap e.symm e.symm.measurable).comap e e.measurable = κ := by
    ext x : 1
    simp only [Kernel.comap_apply, e.symm_apply_apply]
  have hprod : μ.map (fun w => (e (X w), Y w)) =
      μ.map (e ∘ X) ⊗ₘ κ.comap e.symm e.symm.measurable := by
    rw [← Measure.map_map e.measurable hX,
      ← map_compProd_fst (μ.map X) (κ.comap e.symm e.symm.measurable) e.measurable,
      hcomap, compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
      Measure.map_map (e.measurable.prodMap measurable_id) (hX.prodMk hY)]
    rfl
  have h := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (e.measurable.comp hX) hY hprod
  filter_upwards [ae_of_ae_map (e.measurable.comp hX).aemeasurable h] with w hw
  simpa only [Kernel.comap_apply, Function.comp_apply, e.symm_apply_apply] using hw

theorem condDistrib_covariant {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {μ : Measure α} [IsFiniteMeasure μ] {X : α → β} {Y : α → γ}
    (hX : Measurable X) (hY : Measurable Y) {f : α → α}
    (hf : MeasurePreserving f μ μ) (e : β ≃ᵐ β) {g : γ → γ} (hg : Measurable g)
    (hXf : ∀ w, X (f w) = e (X w)) (hYf : ∀ᵐ w ∂μ, Y (f w) = g (Y w)) :
    ∀ᵐ w ∂μ, (condDistrib Y X μ (X w)).map g = condDistrib Y X μ (X (f w)) := by
  have hm : condDistrib Y X μ =ᵐ[μ.map (X ∘ f)]
      condDistrib (Y ∘ f) (X ∘ f) μ := by
    simpa only [hf.map_eq] using
      (condDistrib_map (X := X) (Y := Y) (f := f)
        (hX.aemeasurable) (hY.aemeasurable) hf.aemeasurable)
  have heq : condDistrib (Y ∘ f) (X ∘ f) μ = condDistrib (g ∘ Y) (e ∘ X) μ :=
    condDistrib_congr hYf (Eventually.of_forall hXf)
  have hg' := condDistrib_comp (μ := μ) hX.aemeasurable hY.aemeasurable hg
  filter_upwards [ae_of_ae_map (hX.comp hf.measurable).aemeasurable hm,
    condDistrib_comp_equiv hX (hg.comp hY) e,
    ae_of_ae_map hX.aemeasurable hg'] with w h₁ h₂ h₃
  change condDistrib Y X μ (X (f w)) =
    condDistrib (Y ∘ f) (X ∘ f) μ (X (f w)) at h₁
  rw [heq, hXf] at h₁
  simpa only [Kernel.map_apply _ hg, hXf] using
    h₃.symm.trans (h₂.symm.trans h₁.symm)

theorem measurePreserving_compProd_of_covariant {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [SFinite μ]
    {κ : Kernel α β} [IsSFiniteKernel κ] {f : α → α} {g : β → β}
    (hf : MeasurePreserving f μ μ) (hg : Measurable g)
    (hκ : ∀ᵐ w ∂μ, (κ w).map g = κ (f w)) :
    MeasurePreserving (Prod.map f g) (μ ⊗ₘ κ) (μ ⊗ₘ κ) := by
  refine ⟨hf.measurable.prodMap hg, ?_⟩
  ext s hs
  rw [Measure.map_apply (hf.measurable.prodMap hg) hs,
    Measure.compProd_apply ((hf.measurable.prodMap hg) hs), Measure.compProd_apply hs]
  calc
    ∫⁻ w, κ w (Prod.mk w ⁻¹' (Prod.map f g ⁻¹' s)) ∂μ =
        ∫⁻ w, κ (f w) (Prod.mk (f w) ⁻¹' s) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hκ] with w hw
      rw [← hw, Measure.map_apply hg (measurable_prodMk_left hs)]
      rfl
    _ = ∫⁻ w, κ w (Prod.mk w ⁻¹' s) ∂μ :=
      hf.lintegral_comp (Kernel.measurable_kernel_prodMk_left hs)

theorem exists_measurable_atom_selector {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β] [Nonempty β]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    ∃ f : α → β, Measurable f ∧
      ∀ a b, (∀ᵐ c ∂κ a, c = b) → f a = b := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat β
  have hex (a : α) : ∃ n, κ a {e n} ≠ 0 := by
    by_contra! h
    have hz : ∀ b : β, κ a {b} = 0 := by
      intro b
      obtain ⟨n, rfl⟩ := he b
      exact h n
    have hzero := measure_iUnion_null hz
    simp only [iUnion_of_singleton, measure_univ] at hzero
    exact one_ne_zero hzero
  let f : α → β := fun a => e (Nat.find (hex a))
  have hf : Measurable f := by
    exact Measurable.of_discrete.comp (measurable_find hex fun n =>
      (measurableSet_eq_fun (Kernel.measurable_coe κ (measurableSet_singleton (e n)))
        measurable_const).compl)
  refine ⟨f, hf, fun a b hb => ?_⟩
  by_contra hab
  have hz : κ a {f a} = 0 := measure_mono_null
    (fun c hc => by
      change c ≠ b
      rwa [mem_singleton_iff.mp hc]) (ae_iff.mp hb)
  exact Nat.find_spec (hex a) hz

theorem exists_measurable_of_conditional_draw_eq {α β ι γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [Countable γ] [Nonempty γ]
    {μ : Measure α} (κ : Kernel β (ι → γ)) [IsMarkovKernel κ]
    {X : α → β} {Y : α → ι → γ}
    (h : ∀ᵐ w ∂μ, ∀ᵐ a ∂κ (X w), a = Y w) :
    ∃ F : β → ι → γ, Measurable F ∧ ∀ᵐ w ∂μ, F (X w) = Y w := by
  have hselect (x : ι) : ∃ f : β → γ, Measurable f ∧
      ∀ b c, (∀ᵐ a ∂(κ.map (fun a => a x)) b, a = c) → f b = c := by
    have := Kernel.IsMarkovKernel.map κ (measurable_pi_apply x)
    exact exists_measurable_atom_selector (κ.map (fun a => a x))
  choose F hFm hF using hselect
  refine ⟨fun b x => F x b, measurable_pi_iff.mpr hFm, ?_⟩
  filter_upwards [h] with w hw
  funext x
  apply hF x (X w) (Y w x)
  rw [Kernel.map_apply _ (measurable_pi_apply x)]
  exact (ae_map_iff (measurable_pi_apply x).aemeasurable
    (measurableSet_eq_fun measurable_id measurable_const)).mpr
      (hw.mono fun a ha => congrFun ha x)

end AhlbergHoffman.A2.PartA
