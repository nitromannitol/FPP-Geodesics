/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Preserved

/-! # Cut means under joint translation of two completions

Random cut means need not vanish. Their equality at consecutive marked
periods is obtained from covariance of the joint world and the prescribed
mean at a deterministic lattice point.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

def worldCutPotential (I : Run P p S) {d : Plane} {ρ : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame d ρ I.U)
    (T : Set Edge) (w v : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (t : ℝ) : I.Ω → ℝ :=
  centeredOccurrence hPF hp hMoment hμ I v (World.road R T w r z)
    (fun ω => cutParameter (World.road R T w r z ω) t)

theorem integrable_worldCutPotential (I : Run P p S) {d : Plane} {ρ : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame d ρ I.U)
    (T : Set Edge) (w v : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (t : ℝ) :
    Integrable (worldCutPotential hPF hp hMoment hμ I R T w v r z t) (I.Q F) :=
  integrable_worldCenteredCut hPF hp hMoment hμ I R T w v r z t

theorem integral_centeredVertexPotential (I : Run P p S) (w : WorldKey) (z : ℤ × ℤ) :
    (∫ ω, Gauges.calibration hPF hp hMoment hμ I.f (Gauges.environment I w ω) 0 z -
      I.f.h (toPlane z) ∂I.Q F) = 0 := by
  let B := Gauges.calibration hPF hp hMoment hμ I.f
  have hB := Gauges.calibration_spec hPF hp hMoment hμ I.f
  have hm := Recipes.Integrator.measurePreserving_environment hPF I w
  have hi : Integrable (fun ω => B (Gauges.environment I w ω) 0 z) (I.Q F) :=
    hm.integrable_comp_of_integrable (hB.integrable 0 z)
  have hmeas : AEStronglyMeasurable (fun q => B q 0 z)
      ((I.Q F).map (Gauges.environment I w)) := by
    rw [hm.map_eq]
    exact (hB.integrable 0 z).aestronglyMeasurable
  have he := integral_map (μ := I.Q F) hm.measurable.aemeasurable hmeas
  rw [hm.map_eq] at he
  have hv : (∫ ω, B (Gauges.environment I w ω) 0 z ∂I.Q F) = I.f.h (toPlane z) := by
    rw [← he, hB.mean, sub_zero]
  change (∫ ω, B (Gauges.environment I w ω) 0 z - I.f.h (toPlane z) ∂I.Q F) = 0
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
  exact sub_eq_zero.mpr hv

/-- The cut and calibration translate in the same joint world. -/
theorem ae_worldCutPotential_covariance (I : Run P p S) {d : Plane} {ρ : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame d ρ I.U)
    (T : Set Edge) (w v : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z δ : ℤ × ℤ) (i : ℤ) (hδ : toPlane δ = (I.n : ℝ) • ((i : ℝ) • d))
    (hT : ∀ e, Bridge.edgeShift δ e ∈ T ↔ e ∈ T)
    (hV : ∀ e, Bridge.edgeShift δ e ∈ Gauges.retained I v ↔ e ∈ Gauges.retained I v)
    (hr : Output.copyShift Output.KeyShift.fixed δ r = r) :
    ∀ᵐ ω ∂I.Q F, worldCutPotential hPF hp hMoment hμ I R T w v r z i ω =
      Gauges.calibration hPF hp hMoment hμ I.f (Gauges.environment I v ω) 0 δ -
        I.f.h (toPlane δ) +
          worldCutPotential hPF hp hMoment hμ I R T w v r z 0 (fixedWorldShift I δ ω) := by
  let B := Gauges.calibration hPF hp hMoment hμ I.f
  have hB := Gauges.calibration_spec hPF hp hMoment hμ I.f
  have hm := Recipes.Integrator.measurePreserving_environment hPF I v
  filter_upwards [ae_worldRoad_covariance hPF I R T w r z δ i hδ hT hr,
    hm.quasiMeasurePreserving.ae hB.identities] with ω hroad hω
  obtain ⟨k, hv, hc⟩ := hroad
  let W := World.road R T w r z
  have hcut := cutParameter_translate k i hc 0
  simp only [zero_add] at hcut
  have hpot := occurrencePotential_reindex hω.1 hω.2.2 k δ hv
    (cutParameter (W (fixedWorldShift I δ ω)) 0)
  rw [← hcut] at hpot
  have hpoint := cutPoint_translate k i δ hv hc 0
  simp only [zero_add] at hpoint
  have he : Gauges.environment I v (fixedWorldShift I δ ω) =
      Shape.shift δ (Gauges.environment I v ω) :=
    environment_fixedWorldShift I (Gauges.retained I v) v δ hV ω
  rw [← he] at hpot
  unfold worldCutPotential centeredOccurrence
  rw [hpot, hpoint, map_add]
  ring

/-- Equal cut means, with both retained regions invariant under the
particular period shift. The random-cut mean itself is not asserted zero. -/
theorem integral_worldCutPotential_eq_zeroCut (I : Run P p S) {d : Plane} {ρ : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame d ρ I.U)
    (T : Set Edge) (w v : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z δ : ℤ × ℤ) (i : ℤ) (hδ : toPlane δ = (I.n : ℝ) • ((i : ℝ) • d))
    (hT : ∀ e, Bridge.edgeShift δ e ∈ T ↔ e ∈ T)
    (hV : ∀ e, Bridge.edgeShift δ e ∈ Gauges.retained I v ↔ e ∈ Gauges.retained I v)
    (hr : Output.copyShift Output.KeyShift.fixed δ r = r) :
    (∫ ω, worldCutPotential hPF hp hMoment hμ I R T w v r z i ω ∂I.Q F) =
      ∫ ω, worldCutPotential hPF hp hMoment hμ I R T w v r z 0 ω ∂I.Q F := by
  have hm := measurePreserving_fixedWorldShift hPF I δ
  have hi := integrable_worldCutPotential hPF hp hMoment hμ I R T w v r z 0
  have his := hm.integrable_comp_of_integrable hi
  have he := Recipes.Integrator.measurePreserving_environment hPF I v
  have hib := (he.integrable_comp_of_integrable
    ((Gauges.calibration_spec hPF hp hMoment hμ I.f).integrable 0 δ)).sub
      (integrable_const (I.f.h (toPlane δ)))
  calc
    _ = ∫ ω, (Gauges.calibration hPF hp hMoment hμ I.f (Gauges.environment I v ω) 0 δ -
        I.f.h (toPlane δ)) +
        worldCutPotential hPF hp hMoment hμ I R T w v r z 0 (fixedWorldShift I δ ω) ∂I.Q F :=
      integral_congr_ae (ae_worldCutPotential_covariance hPF hp hMoment hμ I R T w v r z δ i hδ hT hV hr)
    _ = (∫ ω, Gauges.calibration hPF hp hMoment hμ I.f (Gauges.environment I v ω) 0 δ -
        I.f.h (toPlane δ) ∂I.Q F) +
        ∫ ω, worldCutPotential hPF hp hMoment hμ I R T w v r z 0 (fixedWorldShift I δ ω) ∂I.Q F :=
      integral_add hib his
    _ = _ := by
      rw [integral_centeredVertexPotential hPF hp hMoment hμ I v δ, zero_add]
      exact integral_comp_eq hm hi.aestronglyMeasurable

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
