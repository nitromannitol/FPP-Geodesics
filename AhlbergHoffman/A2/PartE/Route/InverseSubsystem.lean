/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.AeInverse

/-!
# An inverse almost everywhere gives an invertible subsystem of full measure

`exists_invariant_inverse_subsystem_route`: measure preserving maps `T`, `R`
with `R ∘ T = id` and `T ∘ R = id` only `μ`-almost everywhere restrict to mutually inverse measure preserving maps of
a measurable invariant set of full measure.

Proof. Take `X' = aeInvSet μ T R` (`Route/AeInverse`): it is measurable, of full measure, mapped into itself by `T`
and by `R`, and `T`, `R` invert each other on it. A restriction of a measure preserving map to such a set preserves
`μ.comap Subtype.val`: for a measurable `A ⊆ X'` the image of `restrict T ⁻¹' A` is `X' ∩ T ⁻¹' A`, whose measure is
that of `T ⁻¹' A` (`X'` has full measure), hence that of `A`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory Function

namespace AhlbergHoffman.A2.PartE

section Helpers

variable {X : Type*} [MeasurableSpace X]

omit [MeasurableSpace X] in
/-- The image in `X` of the preimage under a restriction of `S` to an invariant set is the preimage of the image
intersected with the invariant set. -/
private theorem invSub_image_preimage {S : X → X} {X' : Set X} (hSX : MapsTo S X' X') (A : Set X') :
    Subtype.val '' (hSX.restrict S X' X' ⁻¹' A) = S ⁻¹' (Subtype.val '' A) ∩ X' := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨hSX.restrict S X' X' y, hy, ?_⟩, y.2⟩
    exact (hSX.val_restrict_apply y).symm
  · rintro ⟨⟨z, hz, hzx⟩, hx⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    have : hSX.restrict S X' X' ⟨x, hx⟩ = z := Subtype.ext (by rw [hSX.val_restrict_apply]; exact hzx.symm)
    simpa [this] using hz

/-- The restriction of a measure preserving map to a measurable invariant set of full measure preserves the
restriction of the measure. -/
private theorem invSub_measurePreserving_restrict {μ : Measure X} {S : X → X} {X' : Set X}
    (hS : MeasurePreserving S μ μ) (hX' : MeasurableSet X') (hnull : μ X'ᶜ = 0) (hSX : MapsTo S X' X') :
    MeasurePreserving (hSX.restrict S X' X') (μ.comap Subtype.val) (μ.comap Subtype.val) := by
  have he : MeasurableEmbedding (Subtype.val : X' → X) := MeasurableEmbedding.subtype_coe hX'
  have hmeas : Measurable (hSX.restrict S X' X') :=
    (hS.measurable.comp measurable_subtype_coe).subtype_mk
  refine ⟨hmeas, ?_⟩
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hmeas hA, he.comap_apply, he.comap_apply, invSub_image_preimage hSX,
    measure_inter_conull hnull, ← hS.measure_preimage (he.measurableSet_image.2 hA).nullMeasurableSet]

end Helpers

theorem exists_invariant_inverse_subsystem_route {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T R : X → X} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hinv : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x) :
    ∃ (X' : Set X) (hTX : MapsTo T X' X') (hRX : MapsTo R X' X'), MeasurableSet X' ∧ μ X'ᶜ = 0 ∧
      (∀ x ∈ X', R (T x) = x ∧ T (R x) = x) ∧
      MeasurePreserving (hTX.restrict T X' X') (μ.comap Subtype.val) (μ.comap Subtype.val) ∧
      MeasurePreserving (hRX.restrict R X' X') (μ.comap Subtype.val) (μ.comap Subtype.val) ∧
      LeftInverse (hRX.restrict R X' X') (hTX.restrict T X' X') ∧
      RightInverse (hRX.restrict R X' X') (hTX.restrict T X' X') := by
  have hmeas : MeasurableSet (aeInvSet μ T R) := measurableSet_aeInvSet hT hR
  have hnull : μ (aeInvSet μ T R)ᶜ = 0 := ae_iff.1 (ae_mem_aeInvSet hT hR hinv)
  refine ⟨aeInvSet μ T R, mapsTo_aeInvSet_left, mapsTo_aeInvSet_right, hmeas, hnull,
    fun x hx => inv_of_mem_aeInvSet hx,
    invSub_measurePreserving_restrict hT hmeas hnull _,
    invSub_measurePreserving_restrict hR hmeas hnull _, ?_, ?_⟩
  · intro x
    exact Subtype.ext (by
      rw [mapsTo_aeInvSet_right.val_restrict_apply, mapsTo_aeInvSet_left.val_restrict_apply]
      exact (inv_of_mem_aeInvSet x.2).1)
  · intro x
    exact Subtype.ext (by
      rw [mapsTo_aeInvSet_left.val_restrict_apply, mapsTo_aeInvSet_right.val_restrict_apply]
      exact (inv_of_mem_aeInvSet x.2).2)

end AhlbergHoffman.A2.PartE
