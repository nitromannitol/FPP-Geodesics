/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SPreservesMVarPreserve

/-! # Measurable translated maps on full marked sections -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour
namespace MarkedCrossingAux

/-- Full level events transfer to full events of the lifted current. -/
theorem ae_markedLevelCurrent {D : MarkedVarData} {W : Set (Config × Slope × ℝ)}
    (hw : ∀ q ∈ W, q.2.2 ∈ Ioo 0 (D.L q.1 q.2.1)) (ν : Measure MarkedLevel)
    (hm : ∀ i, MeasurableSet (markedLevelOut D W i)) {U : Set (MarkedState D)} (hU : MeasurableSet U)
    (hfull : ∀ᵐ p ∂ν, ∀ i : Fin 4, ∀ hp : p ∈ markedLevelOut D W i,
      markedLevelState hw i ⟨p, hp⟩ ∈ U) : ∀ᵐ ξ ∂markedLevelCurrent hw ν, ξ ∈ U := by
  apply mem_ae_iff.mpr
  change markedLevelCurrent hw ν Uᶜ = 0
  rw [markedLevelCurrent_apply hw ν hm hU.compl]
  apply Finset.sum_eq_zero
  intro i hi
  apply measure_mono_null (t := {p | ¬ ∀ i : Fin 4, ∀ hp : p ∈ markedLevelOut D W i,
    markedLevelState hw i ⟨p, hp⟩ ∈ U}) _ (ae_iff.mp hfull)
  intro p hp
  obtain ⟨ho, ha⟩ := (mem_markedLevelPull hw i Uᶜ p).mp hp
  exact fun h => ha (h i ho)

/-- Evaluating a countable measurable family at a measurable index is measurable. -/
theorem measurable_countable_eval {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Countable β] [MeasurableSingletonClass β]
    (f : β → α → γ) (hf : ∀ b, Measurable (f b)) (b : α → β) (hb : Measurable b) :
    Measurable (fun a => f (b a) a) := by
  have hm : Measurable (fun p : α × β => f p.2 p.1) := measurable_from_prod_countable_left hf
  exact hm.comp (measurable_id.prodMk hb)

/-- The coordinate formula for a translated crossing is measurable on any joint Borel domain. -/
theorem measurable_marked_translation {D : MarkedVarData} {U : Set (MarkedState D)}
    (hprof : ∀ x, Measurable (fun ξ : U => Profile (D.bAt ξ.1.ρ) ξ.1.ω ξ.1.t x))
    (hr : ∀ z, Measurable (fun ξ : U => rParam (D.lAt ξ.1.ρ) (D.bAt ξ.1.ρ) ξ.1.ω z ξ.1.t))
    (hm : ∀ z, Measurable (fun ξ : U => mShift (D.bAt ξ.1.ρ) ξ.1.ω z ξ.1.t))
    (T : MarkedState D → MarkedState D) (z : U → Vertex) (j : U → Fin 4)
    (hz : Measurable z) (hj : Measurable j)
    (heq : ∀ ξ : U, MarkedState.coord (T ξ) =
      (latticeShift (z ξ) ξ.1.ω, ξ.1.ρ, rParam (D.lAt ξ.1.ρ) (D.bAt ξ.1.ρ) ξ.1.ω (z ξ) ξ.1.t,
        (ξ.1.s - Profile (D.bAt ξ.1.ρ) ξ.1.ω ξ.1.t (z ξ)) / mShift (D.bAt ξ.1.ρ) ξ.1.ω (z ξ) ξ.1.t,
        0, j ξ)) : Measurable (fun ξ : U => T ξ) := by
  have hc : Measurable (fun ξ : U => MarkedState.coord ξ.1) :=
    (measurable_marked_coord D).comp measurable_subtype_coe
  have hθ : Measurable (fun ξ : U => latticeShift (z ξ) ξ.1.ω) :=
    measurable_countable_eval (fun (z : Vertex) (ξ : U) => latticeShift z ξ.1.ω)
      (fun z => (measurable_latticeShift z).comp hc.fst) z hz
  have hrv := measurable_countable_eval _ hr z hz
  have hmv := measurable_countable_eval _ hm z hz
  have hpv := measurable_countable_eval _ hprof z hz
  apply measurable_comap_iff.mpr
  change Measurable (fun ξ : U => MarkedState.coord (T ξ))
  simp_rw [heq]
  exact hθ.prodMk (hc.snd.fst.prodMk (hrv.prodMk
    ((hc.snd.snd.snd.fst.sub hpv).div hmv |>.prodMk (measurable_const.prodMk hj))))

end MarkedCrossingAux
end AhlbergHoffman.A2.PartF
