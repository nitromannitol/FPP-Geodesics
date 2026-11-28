/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Probability.Kernel.Deterministic
public import AhlbergHoffman.A2.PartD.Infra.CovariantKernel

/-!
# The conditionally independent redraw kernel on a product

For a probability measure `Q` on `A × B` (`B` standard Borel) the kernel `x ↦ δ_{x.1} ⊗ Q.condKernel x.1`
redraws the second coordinate independently given the first. We compute the law of `Q ⊗ κ`:
its second marginal is `Q`, it is symmetric, and it is invariant under a product symmetry of `Q`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace AhlbergHoffman.A2.PartD

section Generic

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]

/-- The redraw kernel on `A × B`: keep the first coordinate, redraw the second from the
conditional law given it. -/
noncomputable def redrawProd (Q : Measure (A × B)) [IsFiniteMeasure Q] : Kernel (A × B) (A × B) :=
  Kernel.deterministic Prod.fst measurable_fst ×ₖ Q.condKernel.comap Prod.fst measurable_fst

theorem redrawProd_apply (Q : Measure (A × B)) [IsFiniteMeasure Q] (x : A × B) :
    redrawProd Q x = (Q.condKernel x.1).map (Prod.mk x.1) := by
  rw [redrawProd, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply,
    Measure.dirac_prod]

instance (Q : Measure (A × B)) [IsFiniteMeasure Q] : IsMarkovKernel (redrawProd Q) := by
  unfold redrawProd; infer_instance

theorem redrawProd_apply_set (Q : Measure (A × B)) [IsFiniteMeasure Q] (x : A × B) {t : Set (A × B)}
    (ht : MeasurableSet t) : redrawProd Q x t = Q.condKernel x.1 {b | (x.1, b) ∈ t} := by
  rw [redrawProd_apply, Measure.map_apply measurable_prodMk_left ht]; rfl

theorem redraw_disint (Q : Measure (A × B)) [IsFiniteMeasure Q] : Q.fst ⊗ₘ Q.condKernel = Q :=
  Measure.disintegrate Q Q.condKernel

/-- The law of `Q ⊗ κ`, as an iterated integral. -/
theorem redrawProd_compProd_apply (Q : Measure (A × B)) [IsFiniteMeasure Q]
    {s : Set ((A × B) × (A × B))} (hs : MeasurableSet s) :
    (Q ⊗ₘ redrawProd Q) s = ∫⁻ a, ∫⁻ b, ∫⁻ b', s.indicator 1 ((a, b), (a, b'))
      ∂Q.condKernel a ∂Q.condKernel a ∂Q.fst := by
  rw [Measure.compProd_apply hs]
  have hm : Measurable fun x : A × B => redrawProd Q x (Prod.mk x ⁻¹' s) :=
    Kernel.measurable_kernel_prodMk_left hs
  have h1 : ∫⁻ x, redrawProd Q x (Prod.mk x ⁻¹' s) ∂Q
      = ∫⁻ x, redrawProd Q x (Prod.mk x ⁻¹' s) ∂(Q.fst ⊗ₘ Q.condKernel) := by
    rw [redraw_disint]
  rw [h1, Measure.lintegral_compProd hm]
  refine lintegral_congr fun a => lintegral_congr fun b => ?_
  have hset : MeasurableSet {b' | ((a, b), (a, b')) ∈ s} :=
    hs.preimage (by fun_prop)
  rw [redrawProd_apply_set Q _ (measurable_prodMk_left hs)]
  exact (lintegral_indicator_one hset).symm

theorem redrawProd_marginal (Q : Measure (A × B)) [IsProbabilityMeasure Q] :
    (Q ⊗ₘ redrawProd Q).map Prod.snd = Q := by
  ext t ht
  rw [Measure.map_apply measurable_snd ht, redrawProd_compProd_apply Q (measurable_snd ht)]
  have := Measure.compProd_apply (μ := Q.fst) (κ := Q.condKernel) ht
  rw [redraw_disint] at this
  rw [this]
  refine lintegral_congr fun a => ?_
  have hset : MeasurableSet {b' | (a, b') ∈ t} := ht.preimage (by fun_prop)
  have : ∀ b : B, ∫⁻ b', (Prod.snd ⁻¹' t).indicator 1 ((a, b), (a, b')) ∂Q.condKernel a
      = Q.condKernel a (Prod.mk a ⁻¹' t) := fun b => by
    exact lintegral_indicator_one hset
  simp_rw [this]
  rw [lintegral_const, measure_univ, mul_one]

theorem redrawProd_swap (Q : Measure (A × B)) [IsProbabilityMeasure Q] :
    (Q ⊗ₘ redrawProd Q).map Prod.swap = Q ⊗ₘ redrawProd Q := by
  ext s hs
  rw [Measure.map_apply measurable_swap hs, redrawProd_compProd_apply Q (measurable_swap hs),
    redrawProd_compProd_apply Q hs]
  refine lintegral_congr fun a => ?_
  rw [lintegral_lintegral_swap]
  · rfl
  · refine Measurable.aemeasurable ?_
    exact (Measurable.indicator measurable_const hs).comp (by fun_prop) |>.comp (by fun_prop)

/-- A covariant kernel gives an invariant joining. -/
theorem compProd_map_prodMap_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (Q : Measure X) [IsFiniteMeasure Q] (κ : Kernel X Y) [IsMarkovKernel κ] {G : X → X}
    (hG : MeasurePreserving G Q Q) {G' : Y → Y} (hG' : Measurable G')
    (hκ : ∀ᵐ x ∂Q, κ (G x) = (κ x).map G') :
    (Q ⊗ₘ κ).map (Prod.map G G') = Q ⊗ₘ κ := by
  ext s hs
  have hm : Measurable (Prod.map G G') := hG.measurable.prodMap hG'
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
  have hf : Measurable fun y => κ y (Prod.mk y ⁻¹' s) := Kernel.measurable_kernel_prodMk_left hs
  rw [← hG.lintegral_comp hf]
  refine lintegral_congr_ae ?_
  filter_upwards [hκ] with x hx
  rw [hx, Measure.map_apply hG' (measurable_prodMk_left hs)]
  rfl

theorem redrawProd_invariant (Q : Measure (A × B)) [IsProbabilityMeasure Q] (T : A ≃ᵐ A)
    (S : B ≃ᵐ B) (hQ : MeasurePreserving (Prod.map T S) Q Q) :
    (Q ⊗ₘ redrawProd Q).map (Prod.map (Prod.map T S) (Prod.map T S)) = Q ⊗ₘ redrawProd Q := by
  have hμ : MeasurePreserving T Q.fst Q.fst := by
    refine ⟨T.measurable, ?_⟩
    have h1 : Q.fst = Q.map Prod.fst := rfl
    rw [h1, Measure.map_map T.measurable measurable_fst]
    have : (T ∘ Prod.fst : A × B → A) = Prod.fst ∘ Prod.map T S := rfl
    rw [this, ← Measure.map_map measurable_fst (T.measurable.prodMap S.measurable), hQ.map_eq]
  have hinv : (Q.fst ⊗ₘ Q.condKernel).map (Prod.map T S) = Q.fst ⊗ₘ Q.condKernel := by
    rw [redraw_disint]; exact hQ.map_eq
  have hae := ae_kernel_apply_eq_map_of_map_eq T hμ S.measurable hinv
  refine compProd_map_prodMap_eq Q _ hQ (T.measurable.prodMap S.measurable) ?_
  have hae' : ∀ᵐ x ∂Q, Q.condKernel (T x.1) = (Q.condKernel x.1).map S :=
    ae_of_ae_map (μ := Q) (f := Prod.fst) measurable_fst.aemeasurable hae
  filter_upwards [hae'] with x hx
  obtain ⟨a, b⟩ := x
  rw [redrawProd_apply, redrawProd_apply, Measure.map_map (T.measurable.prodMap S.measurable)
    measurable_prodMk_left]
  simp only [Prod.map_apply]
  rw [hx, Measure.map_map measurable_prodMk_left S.measurable]
  rfl

section Transport

variable {X : Type*} [MeasurableSpace X]

/-- The redraw kernel on `X`, transported through a measurable equivalence `X ≃ᵐ A × B`. -/
noncomputable def redrawKernel (Φ : X ≃ᵐ A × B) (P : Measure X) [IsFiniteMeasure P] : Kernel X X :=
  ((redrawProd (P.map Φ)).comap Φ Φ.measurable).map Φ.symm

theorem redrawKernel_apply (Φ : X ≃ᵐ A × B) (P : Measure X) [IsFiniteMeasure P] (x : X) :
    redrawKernel Φ P x = (redrawProd (P.map Φ) (Φ x)).map Φ.symm := by
  rw [redrawKernel, Kernel.map_apply _ Φ.symm.measurable, Kernel.comap_apply]

instance redrawKernel_markov (Φ : X ≃ᵐ A × B) (P : Measure X) [IsFiniteMeasure P]
    [IsProbabilityMeasure P] : IsMarkovKernel (redrawKernel Φ P) := by
  have : IsMarkovKernel (redrawProd (P.map Φ)) := inferInstance
  unfold redrawKernel
  exact Kernel.IsMarkovKernel.map _ Φ.symm.measurable

theorem redrawKernel_compProd (Φ : X ≃ᵐ A × B) (P : Measure X) [IsProbabilityMeasure P] :
    P ⊗ₘ redrawKernel Φ P =
      ((P.map Φ) ⊗ₘ redrawProd (P.map Φ)).map (Prod.map Φ.symm Φ.symm) := by
  ext s hs
  have hm : Measurable (Prod.map Φ.symm Φ.symm) := Φ.symm.measurable.prodMap Φ.symm.measurable
  rw [Measure.map_apply hm hs, Measure.compProd_apply hs, Measure.compProd_apply (hm hs),
    lintegral_map_equiv (fun y => redrawProd (P.map Φ) y (Prod.mk y ⁻¹' (Prod.map Φ.symm Φ.symm ⁻¹' s)))
      Φ]
  refine lintegral_congr fun x => ?_
  rw [redrawKernel_apply, Measure.map_apply Φ.symm.measurable (measurable_prodMk_left hs)]
  congr 1
  ext y
  simp

omit [StandardBorelSpace B] [Nonempty B] in
theorem map_symm_map (Φ : X ≃ᵐ A × B) (P : Measure X) : (P.map Φ).map Φ.symm = P := by
  rw [Measure.map_map Φ.symm.measurable Φ.measurable]
  simp

theorem exists_redrawKernel_generic (Φ : X ≃ᵐ A × B) [MeasurableSingletonClass A]
    (P : Measure X) [IsProbabilityMeasure P] :
    ∃ κ : Kernel X X, IsMarkovKernel κ ∧ (∀ x y, (Φ x).1 = (Φ y).1 → κ x = κ y) ∧
      (∀ x, ∀ᵐ y ∂κ x, (Φ y).1 = (Φ x).1) ∧ (P ⊗ₘ κ).map Prod.snd = P ∧
      (P ⊗ₘ κ).map Prod.swap = P ⊗ₘ κ ∧
      ∀ (g : X → X) (T : A ≃ᵐ A) (S : B ≃ᵐ B), MeasurePreserving g P P →
        (∀ x, Φ (g x) = (T (Φ x).1, S (Φ x).2)) → (P ⊗ₘ κ).map (Prod.map g g) = P ⊗ₘ κ := by
  refine ⟨redrawKernel Φ P, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    rw [redrawKernel_apply, redrawKernel_apply, redrawProd_apply, redrawProd_apply, h]
  · intro x
    rw [redrawKernel_apply, redrawProd_apply, Measure.map_map Φ.symm.measurable
      measurable_prodMk_left, ae_map_iff]
    · exact Filter.Eventually.of_forall fun b => by simp
    · exact (Φ.symm.measurable.comp measurable_prodMk_left).aemeasurable
    · exact (measurable_fst.comp Φ.measurable) (measurableSet_singleton ((Φ x).1))
  · rw [redrawKernel_compProd, Measure.map_map measurable_snd
      (Φ.symm.measurable.prodMap Φ.symm.measurable)]
    have : (Prod.snd ∘ Prod.map Φ.symm Φ.symm : (A × B) × (A × B) → X) = Φ.symm ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map Φ.symm.measurable measurable_snd, redrawProd_marginal,
      map_symm_map]
  · rw [redrawKernel_compProd, Measure.map_map measurable_swap
      (Φ.symm.measurable.prodMap Φ.symm.measurable)]
    have : (Prod.swap ∘ Prod.map Φ.symm Φ.symm : (A × B) × (A × B) → X × X)
        = Prod.map Φ.symm Φ.symm ∘ Prod.swap := rfl
    rw [this, ← Measure.map_map (Φ.symm.measurable.prodMap Φ.symm.measurable) measurable_swap,
      redrawProd_swap]
  · intro g T S hg hΦ
    have hGΦ : (Prod.map T S ∘ Φ : X → A × B) = Φ ∘ g := by
      funext x; exact (hΦ x).symm
    have hQ : MeasurePreserving (Prod.map T S) (P.map Φ) (P.map Φ) := by
      refine ⟨T.measurable.prodMap S.measurable, ?_⟩
      rw [Measure.map_map (T.measurable.prodMap S.measurable) Φ.measurable, hGΦ,
        ← Measure.map_map Φ.measurable hg.measurable, hg.map_eq]
    have hgΨ : ∀ z : A × B, g (Φ.symm z) = Φ.symm (Prod.map T S z) := by
      intro z
      apply Φ.injective
      rw [hΦ, MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]
      rfl
    have e1 : (Prod.map g g ∘ Prod.map Φ.symm Φ.symm : (A × B) × (A × B) → X × X)
        = Prod.map Φ.symm Φ.symm ∘ Prod.map (Prod.map T S) (Prod.map T S) := by
      funext ⟨u, v⟩
      simp only [Function.comp_apply, Prod.map_apply, hgΨ]
    rw [redrawKernel_compProd, Measure.map_map (hg.measurable.prodMap hg.measurable)
      (Φ.symm.measurable.prodMap Φ.symm.measurable), e1,
      ← Measure.map_map (Φ.symm.measurable.prodMap Φ.symm.measurable)
      ((T.measurable.prodMap S.measurable).prodMap (T.measurable.prodMap S.measurable)),
      redrawProd_invariant _ T S hQ]

end Transport

end Generic

end AhlbergHoffman.A2.PartD
