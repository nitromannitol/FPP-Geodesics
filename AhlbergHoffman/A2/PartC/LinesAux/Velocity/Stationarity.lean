/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Extension
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Measure preservation for bijective recentering maps -/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartC.Velocity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} {Q : Measure Ω}
  {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}

/-- Each translation of a stationary extension is a measurable equivalence. -/
def actEquiv (hE : R418.IsStationaryExtension P Q τ π) (z : ℤ × ℤ) : Ω ≃ᵐ Ω where
  toFun := τ z
  invFun := τ (-z)
  left_inv := hE.act_neg_act z
  right_inv := hE.act_act_neg z
  measurable_toFun := hE.measurable_act z
  measurable_invFun := hE.measurable_act (-z)

theorem measurable_recenter (hE : R418.IsStationaryExtension P Q τ π)
    {a : Ω → ℤ × ℤ} (ha : Measurable a) : Measurable (fun w => τ (a w) w) := by
  have hm : Measurable (fun p : Ω × (ℤ × ℤ) => τ p.2 p.1) :=
    measurable_from_prod_countable_left hE.measurable_act
  exact hm.comp (measurable_id.prodMk ha)

/-- A bijective measurable map which moves each state by a measurable lattice translation
preserves the stationary measure. The partition is countable, and its images are disjoint. -/
theorem measurePreserving_recenter [StandardBorelSpace Ω]
    (hE : R418.IsStationaryExtension P Q τ π) {a : Ω → ℤ × ℤ} (ha : Measurable a)
    (hb : Function.Bijective (fun w => τ (a w) w)) :
    MeasurePreserving (fun w => τ (a w) w) Q Q := by
  let T : Ω → Ω := fun w => τ (a w) w
  have hm : Measurable T := measurable_recenter hE ha
  have he : MeasurableEmbedding T := hm.measurableEmbedding hb.1
  have hi : ∀ A : Set Ω, MeasurableSet A → Q (T '' A) = Q A := by
    intro A hA
    let B : (ℤ × ℤ) → Set Ω := fun z => A ∩ a ⁻¹' {z}
    have hB : ∀ z, MeasurableSet (B z) := fun z => hA.inter (ha (measurableSet_singleton z))
    have hU : ⋃ z, B z = A := by
      ext w
      simp only [mem_iUnion, B, mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨_, hw, _⟩ => hw, fun hw => ⟨a w, hw, rfl⟩⟩
    have hd : Pairwise (fun z v => Disjoint (B z) (B v)) := by
      intro z v hzv
      apply disjoint_left.2
      rintro w ⟨_, hw⟩ ⟨_, hv⟩
      exact hzv (hw.symm.trans hv)
    have hid : Pairwise (fun z v => Disjoint (T '' B z) (T '' B v)) := by
      intro z v hzv
      exact (hd hzv).image hb.1.injOn (subset_univ _) (subset_univ _)
    have hz : ∀ z, Q (T '' B z) = Q (B z) := by
      intro z
      have hset : T '' B z = τ z '' B z := by
        apply image_congr
        intro w hw
        change τ (a w) w = τ z w
        rw [show a w = z from hw.2]
      rw [hset]
      have hh := (hE.measurePreserving_act z).measure_preimage
        ((actEquiv hE z).measurableSet_image.2 (hB z)).nullMeasurableSet
      change Q (τ z ⁻¹' (τ z '' B z)) = Q (τ z '' B z) at hh
      have hτinj : Function.Injective (τ z) := (actEquiv hE z).injective
      rw [preimage_image_eq _ hτinj] at hh
      exact hh.symm
    calc
      Q (T '' A) = Q (⋃ z, T '' B z) := by rw [← image_iUnion, hU]
      _ = ∑' z, Q (T '' B z) := measure_iUnion hid (fun z => he.measurableSet_image.2 (hB z))
      _ = ∑' z, Q (B z) := tsum_congr hz
      _ = Q A := by rw [← measure_iUnion hd hB, hU]
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hm hA]
  have hh := hi (T ⁻¹' A) (hm hA)
  rw [image_preimage_eq A hb.2] at hh
  exact hh.symm

/-- A measurable conull set can be chosen invariant under every lattice translation, inside
any almost sure property. -/
theorem exists_invariant_conull (hE : R418.IsStationaryExtension P Q τ π) {p : Ω → Prop}
    (hp : ∀ᵐ w ∂Q, p w) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ w ∂Q, w ∈ G) ∧ (∀ w ∈ G, p w) ∧
      ∀ z w, τ z w ∈ G ↔ w ∈ G := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  let G : Set Ω := ⋂ z, (τ z) ⁻¹' Nᶜ
  have hG : MeasurableSet G := MeasurableSet.iInter fun z => (hE.measurable_act z) hNm.compl
  have hfull : ∀ᵐ w ∂Q, w ∈ G := by
    have hn : ∀ᵐ w ∂Q, w ∉ N :=
      ae_iff.2 (by simpa only [not_not, ofPred_mem_eq] using hN0)
    simpa only [G, mem_iInter, mem_preimage, mem_compl_iff] using hE.ae_forall_act hn
  refine ⟨G, hG, hfull, ?_, ?_⟩
  · intro w hw
    have hn : w ∉ N := by
      have hh := mem_iInter.1 hw 0
      change τ 0 w ∉ N at hh
      rwa [hE.act_zero] at hh
    by_contra hpw
    exact hn (hNsub hpw)
  · intro z w
    simp only [G, mem_iInter, mem_preimage, mem_compl_iff]
    constructor
    · intro hw v
      have hh := hw (v - z)
      simpa only [← hE.act_add, sub_add_cancel] using hh
    · intro hw v
      rw [← hE.act_add]
      exact hw (v + z)

end AhlbergHoffman.A2.PartC.Velocity
