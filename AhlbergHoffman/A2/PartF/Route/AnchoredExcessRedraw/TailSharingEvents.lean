/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharingSelection
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Count
public import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Borel events with the selected slope

Substitute the unique measurable cylinder selector in a jointly Borel event.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace AnchoredExcessRedrawAux

/-- Substitute a unique selected slope in a Borel event on a product of subtypes. -/
theorem measurableSet_selected_event {C : Canon} {J : Chart} {w : Vertex} {p : List Vertex}
    {E D M : Set Config} {I : Set Slope} {r : Config → Slope}
    (hD : MeasurableSet D) (hM : MeasurableSet M) (hI : MeasurableSet I)
    (hdom : ∀ ω, ω ∈ D ↔ ω ∈ E ∧ ∃ t, IsRhoStar C J ω w p t)
    (hr : ∀ ω ∈ D, IsRhoStar C J ω w p (r ω))
    (hmr : Measurable (fun ω : D => r ω))
    {f : Config → Slope → Prop}
    (hf : MeasurableSet {v : M × I | f v.1 v.2}) :
    MeasurableSet (E ∩ M ∩ {ω | ∃ t, IsRhoStar C J ω w p t ∧ t ∈ I ∧ f ω t}) := by
  let H : Set D := {ω | (ω : Config) ∈ M ∧ r ω ∈ I}
  have hH : MeasurableSet H :=
    (hM.preimage measurable_subtype_coe).inter (hI.preimage hmr)
  let pair : H → M × I := fun ω => (⟨ω.val.val, ω.property.1⟩, ⟨r ω.val, ω.property.2⟩)
  have hpair : Measurable pair :=
    (measurable_subtype_coe.comp measurable_subtype_coe |>.subtype_mk).prodMk
      ((hmr.comp measurable_subtype_coe).subtype_mk)
  have hpre := hf.preimage hpair
  have himg : MeasurableSet ((fun ω : H => (ω.val : Config)) '' {ω | f (ω.val : Config) (r ω.val)}) := by
    have hh := MeasurableSet.subtype_image hH hpre
    have hh' := MeasurableSet.subtype_image hD hh
    simpa only [image_image, Function.comp_def, pair, preimage_ofPred_eq] using hh'
  convert himg using 1
  ext ω
  constructor
  · rintro ⟨⟨hE, hM⟩, t, ht, htI, hft⟩
    have hd := (hdom ω).2 ⟨hE, t, ht⟩
    have heq := rhoStar_unique ht (hr ω hd)
    refine ⟨⟨⟨ω, hd⟩, hM, heq ▸ htI⟩, ?_, rfl⟩
    change f ω (r ω)
    rwa [← heq]
  · rintro ⟨ω', hf', rfl⟩
    have hd := (hdom ω'.val).1 ω'.val.property
    exact ⟨⟨hd.1, ω'.property.1⟩, r ω'.val, hr _ ω'.val.property, ω'.property.2, hf'⟩

end AnchoredExcessRedrawAux
end AhlbergHoffman.A2.PartF
