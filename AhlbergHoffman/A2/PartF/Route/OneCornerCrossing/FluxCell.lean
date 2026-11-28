/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.CrossingMeasure
public import AhlbergHoffman.A2.PartB.CornerFlux.Current

/-!
# Cell displacement and midpoint offsets

Invariance removes the bounded midpoint coboundary. The remaining
integral is the negative of the mean outward cell step.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

noncomputable def referenceMid (i : Fin 4) : Plane :=
  midpoint ℝ (toPlane (corner 0 i)) (toPlane (corner 0 (i + 1)))

noncomputable def outwardStep (ξ : State) : Plane := toPlane (step ξ.i)

noncomputable def midpointOffset (ξ : State) : Plane := referenceMid ξ.i

theorem measurable_outwardStep : Measurable outwardStep :=
  (measurable_of_finite (fun i : Fin 4 => toPlane (step i))).comp
    State.coord_measurable.snd.snd.snd

theorem measurable_midpointOffset : Measurable midpointOffset :=
  (measurable_of_finite _).comp State.coord_measurable.snd.snd.snd

theorem integrable_edge_function {M : Measure State} [IsFiniteMeasure M] (f : Fin 4 → Plane) :
    Integrable (fun ξ : State => f ξ.i) M := by
  have hm : Measurable (fun ξ : State => f ξ.i) :=
    (measurable_of_finite f).comp State.coord_measurable.snd.snd.snd
  refine Integrable.of_bound hm.aestronglyMeasurable (∑ i : Fin 4, ‖f i‖) ?_
  exact Eventually.of_forall fun ξ => Finset.single_le_sum (fun i _ => norm_nonneg (f i))
    (Finset.mem_univ ξ.i)

theorem midDisp_eq_step_offset (A : Config → Vertex → ℝ) (ξ : State) (hq : ξ.q = 0) :
    midDisp A ξ = -outwardStep (crossStep A ξ) +
      midpointOffset (crossStep A ξ) - midpointOffset ξ := by
  have ht : toPlane (step (predEdge (A ξ.ω) ξ.s ξ.q ξ.i + 2)) =
      -toPlane (step (predEdge (A ξ.ω) ξ.s ξ.q ξ.i)) := by
    rw [step_add_two]
    ext j
    fin_cases j <;> simp [toPlane]
  have hc (q : Vertex) (i : Fin 4) :
      toPlane (corner q i) = toPlane q + toPlane (corner 0 i) := by
    ext j
    fin_cases j <;> simp [corner, toPlane]
  simp only [midDisp, crossMid, xMinus, xPlus, crossAt_one, crossAt_zero,
    crossNext, predData, crossStep, moveBack, outwardStep, midpointOffset]
  rw [ht, neg_neg, hq, zero_add]
  dsimp only [referenceMid]
  rw [hc (step (predEdge (A ξ.ω) ξ.s 0 ξ.i)) _,
    hc (step (predEdge (A ξ.ω) ξ.s 0 ξ.i)) _]
  simp only [midpoint_eq_smul_add, invOf_eq_inv]
  module

theorem integral_midDisp_eq_neg_step {P : Measure Config} {A : Config → Vertex → ℝ}
    (hA : ∀ x, AEMeasurable (fun ω => A ω x) P)
    [IsFiniteMeasure (crossMeasure A P)]
    (hS : AEMeasurable (crossStep A) (crossMeasure A P))
    (hmap : (crossMeasure A P).map (crossStep A) = crossMeasure A P) :
    Integrable (midDisp A) (crossMeasure A P) ∧
      ∫ ξ, midDisp A ξ ∂crossMeasure A P = -∫ ξ, outwardStep ξ ∂crossMeasure A P := by
  let M := crossMeasure A P
  have hd : Integrable outwardStep M := integrable_edge_function (fun i => toPlane (step i))
  have hm : Integrable midpointOffset M := integrable_edge_function referenceMid
  have hdS : Integrable (fun ξ => outwardStep (crossStep A ξ)) M :=
    (show Integrable outwardStep (M.map (crossStep A)) from hmap ▸ hd).comp_aemeasurable hS
  have hmS : Integrable (fun ξ => midpointOffset (crossStep A ξ)) M :=
    (show Integrable midpointOffset (M.map (crossStep A)) from hmap ▸ hm).comp_aemeasurable hS
  have he : (midDisp A) =ᵐ[M] (fun ξ => -outwardStep (crossStep A ξ) +
      midpointOffset (crossStep A ξ) - midpointOffset ξ) :=
    (ae_mem_crossSet hA).mono fun ξ h => midDisp_eq_step_offset A ξ h.1
  refine ⟨((hdS.neg.add hmS).sub hm).congr he.symm, ?_⟩
  have hid : ∫ ξ, outwardStep (crossStep A ξ) ∂M = ∫ ξ, outwardStep ξ ∂M := by
    have hh := integral_map hS measurable_outwardStep.aestronglyMeasurable
    rw [hmap] at hh
    exact hh.symm
  have him : ∫ ξ, midpointOffset (crossStep A ξ) ∂M = ∫ ξ, midpointOffset ξ ∂M := by
    have hh := integral_map hS measurable_midpointOffset.aestronglyMeasurable
    rw [hmap] at hh
    exact hh.symm
  have hdneg : Integrable (fun ξ => -outwardStep (crossStep A ξ)) M := hdS.neg
  have hsum : Integrable (fun ξ => -outwardStep (crossStep A ξ) +
      midpointOffset (crossStep A ξ)) M := hdS.neg.add hmS
  change ∫ ξ, midDisp A ξ ∂M = _
  rw [integral_congr_ae he, integral_sub hsum hm,
    integral_add hdneg hmS, integral_neg, hid, him]
  abel

end OneCornerCrossingAux
end AhlbergHoffman.A2.PartF
