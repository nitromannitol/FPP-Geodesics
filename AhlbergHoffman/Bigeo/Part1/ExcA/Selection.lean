/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Analytic.NullMeasurable

/-!
# Measurable versions of unique projected values

Analytic projections are null measurable. Where a measurable relation has exactly one
value (with arbitrary witnesses), that value therefore has a measurable version.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1
open MeasureTheory Set

theorem exists_measurable_unique_projection {X Y Z : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
    (P : Measure X) [SFinite P] (E : Set (X × (Y × Z))) (hE : MeasurableSet E) (d : Y) :
    ∃ f : X → Y, Measurable f ∧
      ∀ᵐ x ∂P, ∀ y, (∃ z, (x, y, z) ∈ E) →
        (∀ y', (∃ z, (x, y', z) ∈ E) → y' = y) → f x = y := by
  classical
  let R : X → Y → Prop := fun x y => ∃ z, (x, y, z) ∈ E
  let U : Set X := {x | ∃! y, R x y}
  let B : Set (X × ((Y × Z) × (Y × Z))) :=
    {p | (p.1, p.2.1) ∈ E ∧ (p.1, p.2.2) ∈ E ∧ p.2.1.1 ≠ p.2.2.1}
  have hB : MeasurableSet B := by
    exact (hE.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
      ((hE.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).inter
        (measurableSet_eq_fun
          (measurable_fst.comp (measurable_fst.comp measurable_snd))
          (measurable_fst.comp (measurable_snd.comp measurable_snd))).compl)
  have hUeq : U = Prod.fst '' E \ Prod.fst '' B := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz⟩, hu⟩
      refine ⟨⟨(x, y, z), hz, rfl⟩, ?_⟩
      rintro ⟨⟨x', ⟨y₁, z₁⟩, y₂, z₂⟩, ⟨h₁, h₂, hn⟩, e⟩
      change x' = x at e
      subst x'
      exact hn ((hu y₁ ⟨z₁, h₁⟩).trans (hu y₂ ⟨z₂, h₂⟩).symm)
    · rintro ⟨⟨⟨x', y, z⟩, hz, e⟩, hn⟩
      change x' = x at e
      subst x'
      refine ⟨y, ⟨z, hz⟩, fun y' hy' => ?_⟩
      obtain ⟨z', hz'⟩ := hy'
      by_contra hne
      exact hn ⟨(x, (y', z'), y, z), ⟨hz', hz, hne⟩, rfl⟩
  have hU : NullMeasurableSet U P := by
    rw [hUeq]
    exact (AhlbergHoffman.nullMeasurableSet_image_of_measurable measurable_fst hE P).diff
      (AhlbergHoffman.nullMeasurableSet_image_of_measurable measurable_fst hB P)
  let f : X → Y := fun x => if h : x ∈ U then h.choose else d
  have hfval : ∀ x ∈ U, R x (f x) := by
    intro x hx
    simp only [f, dite_eq_left hx]
    exact hx.choose_spec.1
  have hf : NullMeasurable f P := by
    intro A hA
    let EA := E ∩ (fun p : X × (Y × Z) => p.2.1) ⁻¹' A
    have hEA : MeasurableSet EA := hE.inter (hA.preimage (measurable_fst.comp measurable_snd))
    have heq : f ⁻¹' A = (U ∩ Prod.fst '' EA) ∪ (Uᶜ ∩ {x | d ∈ A}) := by
      ext x
      by_cases hx : x ∈ U
      · simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hx, not_true_eq_false,
          false_and, or_false, true_and]
        constructor
        · intro hfA
          obtain ⟨z, hz⟩ := hfval x hx
          exact ⟨(x, f x, z), ⟨hz, hfA⟩, rfl⟩
        · rintro ⟨⟨x', y, z⟩, ⟨hz, hy⟩, e⟩
          change x' = x at e
          subst x'
          have : y = f x := by
            simpa only [f, dite_eq_left hx] using hx.choose_spec.2 y ⟨z, hz⟩
          exact this ▸ hy
      · simp [f, hx]
    rw [heq]
    exact (hU.inter (AhlbergHoffman.nullMeasurableSet_image_of_measurable measurable_fst hEA P)).union
      (hU.compl.inter (MeasurableSet.const _).nullMeasurableSet)
  refine ⟨hf.aemeasurable.mk f, hf.aemeasurable.measurable_mk, ?_⟩
  filter_upwards [hf.aemeasurable.ae_eq_mk] with x hx y hy hu
  rw [← hx]
  have h : x ∈ U := ⟨y, hy, hu⟩
  exact hu (f x) (hfval x h)

end AhlbergHoffman.Bigeo.Part1
