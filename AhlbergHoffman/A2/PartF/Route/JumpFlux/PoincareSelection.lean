/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.PoincareCardinality

/-!
# Selection from a Borel relation with at most one value

The projection is a measurable injection on the relation. Its Borel inverse
extends to a total measurable function.
-/

@[expose] public section
open MeasureTheory Set

namespace AhlbergHoffman.A2.PartF
namespace JumpFluxAux

 theorem exists_measurable_singleton_section {D : Set (Config × Slope)}
    (hD : MeasurableSet D)
    (hunique : ∀ ω s t, (ω, s) ∈ D → (ω, t) ∈ D → s = t) :
    ∃ (dom : Set Config) (f : Config → Slope), MeasurableSet dom ∧ Measurable f ∧
      ∀ ω s, (ω ∈ dom ∧ f ω = s) ↔ (ω, s) ∈ D := by
  let : StandardBorelSpace D := hD.standardBorel
  let p : D → Config := fun z => z.val.1
  have hp : Measurable p := measurable_fst.comp measurable_subtype_coe
  have hpinj : Function.Injective p := by
    intro z w h
    apply Subtype.ext
    apply Prod.ext h
    exact hunique z.val.1 z.val.2 w.val.2 z.property (by
      change z.val.1 = w.val.1 at h
      rw [h]
      exact w.property)
  have hpe := hp.measurableEmbedding hpinj
  obtain ⟨f, hf, hfp⟩ := hpe.exists_measurable_extend
    (g := fun z : D => z.val.2) (measurable_snd.comp measurable_subtype_coe)
    (fun _ => ⟨0⟩)
  refine ⟨Set.range p, f, hpe.measurableSet_range, hf, fun ω s => ?_⟩
  constructor
  · rintro ⟨⟨z, rfl⟩, he⟩
    have hz : f (p z) = z.val.2 := congrFun hfp z
    rw [hz] at he
    simpa only [← he] using z.property
  · intro hz
    refine ⟨⟨⟨(ω, s), hz⟩, rfl⟩, ?_⟩
    exact congrFun hfp ⟨(ω, s), hz⟩

end JumpFluxAux
end AhlbergHoffman.A2.PartF
