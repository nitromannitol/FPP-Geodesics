/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Covariant regular conditional distributions

If a measure-preserving map `T` acts on the base and `S` on the fibre so that the joint law
`P ⊗ₘ κ` is invariant under `Prod.map T S`, then `κ (T ω) = (κ ω).map S` almost surely, and a
translation-invariant full event exists for a `ℤ × ℤ` action.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace AhlbergHoffman.A2.PartD

theorem ae_kernel_apply_eq_map_of_map_eq {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] {P : Measure Ω} [IsFiniteMeasure P]
    {κ : Kernel Ω Y} [IsMarkovKernel κ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T P P) {S : Y → Y} (hS : Measurable S)
    (hinv : (P ⊗ₘ κ).map (Prod.map T S) = P ⊗ₘ κ) :
    ∀ᵐ ω ∂P, κ (T ω) = (κ ω).map S := by
  set κ' : Kernel Ω Y := (κ.comap T.symm T.symm.measurable).map S with hκ'
  have hκ'a : ∀ ω', κ' ω' = (κ (T.symm ω')).map S := fun ω' => by
    rw [hκ', Kernel.map_apply _ hS, Kernel.comap_apply]
  have hmeq : P ⊗ₘ κ = P ⊗ₘ κ' := by
    rw [← hinv]
    ext s hs
    have hm : Measurable (Prod.map T S) := T.measurable.prodMap hS
    rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
    rw [hT.lintegral_map_equiv (fun ω' => κ' ω' (Prod.mk ω' ⁻¹' s)) T]
    refine lintegral_congr fun ω => ?_
    rw [hκ'a, T.symm_apply_apply, Measure.map_apply hS (measurable_prodMk_left hs)]
    rfl
  have h1 : κ =ᵐ[P] κ' := Kernel.ae_eq_of_compProd_eq hmeq
  have h2 : ∀ᵐ ω' ∂P, κ ω' = κ' ω' := h1
  have h3 := (hT.quasiMeasurePreserving.ae h2)
  filter_upwards [h3] with ω hω
  rw [hω, hκ'a, T.symm_apply_apply]

theorem exists_invariant_full_kernel_covariant {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y] {P : Measure Ω} [IsFiniteMeasure P]
    {κ : Kernel Ω Y} [IsMarkovKernel κ]
    (T : ℤ × ℤ → Ω ≃ᵐ Ω) (hT : ∀ z, MeasurePreserving (T z) P P)
    (hTadd : ∀ z w ω, T (z + w) ω = T z (T w ω))
    (S : ℤ × ℤ → Y → Y) (hS : ∀ z, Measurable (S z))
    (hinv : ∀ z, (P ⊗ₘ κ).map (Prod.map (T z) (S z)) = P ⊗ₘ κ) :
    ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ = 0 ∧ (∀ z, T z ⁻¹' E = E) ∧
      ∀ ω ∈ E, ∀ z, κ (T z ω) = (κ ω).map (S z) := by
  have hae : ∀ᵐ ω ∂P, ∀ z, κ (T z ω) = (κ ω).map (S z) :=
    ae_all_iff.2 fun z => ae_kernel_apply_eq_map_of_map_eq (T z) (hT z) (hS z) (hinv z)
  obtain ⟨E₀, hE₀sub, hE₀m, hE₀⟩ := exists_measurable_superset_of_null (μ := P)
    (s := {ω | ¬ ∀ z, κ (T z ω) = (κ ω).map (S z)}) (ae_iff.1 hae)
  have hT0 : ∀ ω, T 0 ω = ω := fun ω => by
    have h := hTadd 0 0 ω
    rw [add_zero] at h
    exact ((T 0).injective h).symm
  refine ⟨⋂ z, T z ⁻¹' E₀ᶜ, ?_, ?_, ?_, ?_⟩
  · exact MeasurableSet.iInter fun z => (T z).measurable hE₀m.compl
  · rw [compl_iInter, measure_iUnion_null_iff]
    intro z
    rw [← preimage_compl, compl_compl]
    have := (hT z).measure_preimage hE₀m.nullMeasurableSet
    rw [this, hE₀]
  · intro w
    ext ω
    simp only [mem_preimage, mem_iInter]
    constructor
    · intro h z
      have := h (z - w)
      rwa [← hTadd, sub_add_cancel] at this
    · intro h z
      rw [← hTadd]
      exact h _
  · intro ω hω z
    have h0 : ω ∈ E₀ᶜ := by simpa [hT0] using mem_iInter.1 hω 0
    by_contra hc
    exact h0 (hE₀sub (show ω ∈ {ω | ¬ ∀ z, κ (T z ω) = (κ ω).map (S z)} from fun hh => hc (hh z)))

theorem exists_invariant_full_condKernel_covariant {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {ν : Measure (Ω × Y)}
    [IsFiniteMeasure ν]
    (T : ℤ × ℤ → Ω ≃ᵐ Ω) (hTadd : ∀ z w ω, T (z + w) ω = T z (T w ω))
    (S : ℤ × ℤ → Y → Y) (hS : ∀ z, Measurable (S z))
    (hinv : ∀ z, ν.map (Prod.map (T z) (S z)) = ν) :
    ∃ E : Set Ω, MeasurableSet E ∧ ν.fst Eᶜ = 0 ∧ (∀ z, T z ⁻¹' E = E) ∧
      ∀ ω ∈ E, ∀ z, ν.condKernel (T z ω) = (ν.condKernel ω).map (S z) := by
  refine exists_invariant_full_kernel_covariant (P := ν.fst) (κ := ν.condKernel) T ?_ hTadd S hS ?_
  · intro z
    refine ⟨(T z).measurable, ?_⟩
    have h := congrArg Measure.fst (hinv z)
    rw [Measure.fst, Measure.map_map measurable_fst ((T z).measurable.prodMap (hS z))] at h
    calc _ = Measure.map (T z ∘ Prod.fst) ν := (Measure.map_map (T z).measurable measurable_fst)
      _ = _ := h
  · intro z
    rw [Measure.disintegrate ν ν.condKernel]
    exact hinv z

end AhlbergHoffman.A2.PartD
