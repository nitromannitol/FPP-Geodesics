/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Links
public import AhlbergHoffman.Strict.R415.Integrator.HLocal
import AhlbergHoffman.Strict.Roads.Potential
import Mathlib.MeasureTheory.Function.Floor

/-! # Measurability of the actual world gauge recipes

Finite phase selection is separated from fixed-phase road evaluation.
This avoids expanding the retained-set predicates while elaborating the
measurability composition. No new probability space is introduced here.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator

open AhlbergHoffman.Strict.R415.Integrator

theorem measurable_diagonal {Ω A Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace Y] [Countable A] [MeasurableSingletonClass A]
    (f : A → Ω → Y) (hf : ∀ a, Measurable (f a)) (a : Ω → A) (ha : Measurable a) :
    Measurable (fun ω => f (a ω) ω) := by
  have hall : Measurable (fun q : A × Ω => f q.1 q.2) := measurable_from_prod_countable_right hf
  exact hall.comp (ha.prodMk measurable_id)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem measurable_roadAtPhase (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) :
    Measurable (Gauges.roadAtPhase I w r a) := by
  let z := Gauges.nominalOrigin I r + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a
  let w' := Gauges.inputWorld I w r
  have hA := World.measurable_road I.roads.2.1 (Gauges.retained I w') w' (Gauges.seedCopy I r z) z
  have hB := World.measurable_road I.roads.2.2 (Gauges.retained I w') w' (Gauges.seedCopy I r z) z
  unfold Gauges.roadAtPhase
  split
  · exact hA
  · exact hB

theorem measurable_road (I : Run P p S) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize) :
    Measurable (Gauges.road I w r) := by
  change Measurable (fun ω => Gauges.roadAtPhase I w r (Gauges.phase I r ω) ω)
  exact measurable_diagonal (Gauges.roadAtPhase I w r) (measurable_roadAtPhase I w r)
    (Gauges.phase I r) (Gauges.measurable_phase I r)

theorem measurable_anchorParameter (I : Run P p S) (l : I.Λ) :
    Measurable (Gauges.anchorParameter I l) := by
  have hR := measurable_road I (labelWorld l) l.2.1
  have ha : Measurable (fun ω => cutParameter (Gauges.road I (labelWorld l) l.2.1 ω) (l.2.2.1 : ℝ)) :=
    P1.measurable_cutParameter.comp (hR.prodMk measurable_const)
  have hb : Measurable (fun ω => cutParameter (Gauges.road I (labelWorld l) l.2.1 ω) ((l.2.2.1 : ℝ) + 1)) :=
    P1.measurable_cutParameter.comp (hR.prodMk measurable_const)
  have hc := (Int.measurable_floor.comp ha).add_const (Gauges.occurrenceOffset l.2.2.2)
  exact ha.max (((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hc).min hb)

theorem observation_le (I : Run P p S) (J : Set I.Coord) :
    World.observation J ≤ (MeasurableSpace.pi : MeasurableSpace I.Ω) :=
  iSup₂_le (fun i _ => (measurable_pi_apply i).comap_le)

section Calibration

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem measurable_potential (I : Run P p S) (l : I.Λ) :
    Measurable (Gauges.potential hPF hp hMoment hμ I l) := by
  have hR := measurable_road I (labelWorld l) l.2.1
  have hu := measurable_anchorParameter I l
  have he : Measurable (Gauges.environment I (labelWorld l)) := World.measurable_environment _ _
  have hc := Roads.measurable_occurrencePotential (Gauges.calibration_spec hPF hp hMoment hμ I.f)
    he (P1.measurable_road_rule_iff _ |>.mp hR) hu
  have hx := I.f.h.continuous.measurable.comp (P1.measurable_walkPoint.comp (hR.prodMk hu))
  unfold Gauges.potential Gauges.anchor
  simp_rw [Roads.graphPotential_walkPointGraph]
  exact hc.sub hx

theorem measurable_gauge (I : Run P p S) (l : I.Λ) :
    Measurable (Gauges.gauge hPF hp hMoment hμ I l) := by
  have hk (A : Set I.Coord) (f : I.Ω → ℝ) (hf : Measurable f) :
      Measurable (Access.signedKernel (I.Q F) A f) :=
    (Access.measurable_signedKernel _ A hf).mono (Access.coordinateObservation_le A) le_rfl
  unfold Gauges.gauge
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro a _
  exact ((hk _ _ (measurable_potential hPF hp hMoment hμ I l)).add
    (hk _ _ ((measurable_potential hPF hp hMoment hμ I l).sub
      (measurable_potential hPF hp hMoment hμ I _)))).sub
    (hk _ _ ((measurable_potential hPF hp hMoment hμ I l).sub
      (measurable_potential hPF hp hMoment hμ I _)))

end Calibration
end AhlbergHoffman.Strict.R415.Recipes.Integrator
