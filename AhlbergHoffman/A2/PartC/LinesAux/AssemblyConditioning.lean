/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Probability.Kernel.CondDistrib

/-! # Almost-sure properties under conditioning on a measurable mark -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace AhlbergHoffman.A2.PartC.Assembly

variable {Ω β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace β] {Q : Measure Ω} [IsProbabilityMeasure Q] {U : Ω → β}

/-- Every almost-sure property holds under almost every conditional law, including properties
whose measurable full-measure set is supplied by the original almost-sure assertion. -/
theorem ae_condDistrib_of_ae (hU : Measurable U) {p : Ω → Prop} (hp : ∀ᵐ w ∂Q, p w) :
    ∀ᵐ u ∂(Q.map U), ∀ᵐ w ∂(condDistrib id U Q u), p w := by
  apply Measure.ae_ae_of_ae_comp
  rwa [condDistrib_comp_map hU.aemeasurable measurable_id.aemeasurable, Measure.map_id]

/-- A conditional law is carried by the corresponding fiber of a measurable mark. -/
theorem ae_condDistrib_fiber [MeasurableEq β] (hU : Measurable U) :
    ∀ᵐ u ∂(Q.map U), ∀ᵐ w ∂(condDistrib id U Q u), U w = u := by
  apply Measure.ae_ae_of_ae_compProd (p := fun q : β × Ω => U q.2 = q.1)
  rw [compProd_map_condDistrib hU.aemeasurable measurable_id.aemeasurable]
  exact (ae_map_iff (hU.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (hU.comp measurable_snd) measurable_fst)).2 (by
      filter_upwards with w
      rfl)

/-- Integrating conditional almost-sure assertions recovers the original assertion. -/
theorem ae_of_ae_condDistrib (hU : Measurable U) {p : Ω → Prop}
    (hp : MeasurableSet {w | p w})
    (h : ∀ᵐ u ∂(Q.map U), ∀ᵐ w ∂(condDistrib id U Q u), p w) : ∀ᵐ w ∂Q, p w := by
  have hh := Measure.ae_comp_of_ae_ae hp h
  rwa [condDistrib_comp_map hU.aemeasurable measurable_id.aemeasurable, Measure.map_id] at hh

end AhlbergHoffman.A2.PartC.Assembly
