/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.PhaseSelection
import AhlbergHoffman.Strict.R415.Recipes.Primary.Measurable

/-! # Spatial period defects are independent of the phase coordinates

All sigma-algebras and random functions are on the actual `I.Ω`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

def phaseCoordinates (I : Run P p S) : Set I.Coord :=
  {i | ∃ w x, i = .inr (.inr (w, x))}

@[instance_reducible] def spatialSigma (I : Run P p S) : MeasurableSpace I.Ω :=
  World.observation (phaseCoordinates I)ᶜ

theorem observation_le (I : Run P p S) (J : Set I.Coord) :
    World.observation J ≤ inferInstanceAs (MeasurableSpace I.Ω) :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

theorem indep_spatial_phase (I : Run P p S) :
    Indep (spatialSigma I) (Fields.phaseSigma (I := I)) (I.Q F) :=
  World.indep_of_disjoint F disjoint_compl_left

theorem measurable_phase_phaseSigma (I : Run P p S)
    (r : RoadCopy I.periods I.plan.phaseSize) :
    Measurable[Fields.phaseSigma (I := I)] (Gauges.phase I r) := by
  unfold Gauges.phase
  split
  · exact World.measurable_coordinate ⟨_, _, rfl⟩
  · exact measurable_const

theorem measurable_environment_spatial (I : Run P p S) (T : Set Edge) (w : WorldKey) :
    Measurable[spatialSigma I] (World.environment T w) := by
  let : MeasurableSpace I.Ω := spatialSigma I
  apply measurable_pi_iff.mpr
  intro e
  apply World.measurable_coordinate
  unfold phaseCoordinates World.environmentCoordinate
  split_ifs <;> simp

theorem measurable_seeds_spatial (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) :
    letI := I.U.sampleMeasurable
    Measurable[spatialSigma I] (World.seeds r) := by
  let : MeasurableSpace I.Ω := spatialSigma I
  let := I.U.sampleMeasurable
  apply measurable_pi_iff.mpr
  intro i
  exact World.measurable_coordinate (by simp [phaseCoordinates])

theorem measurable_road_spatial (I : Run P p S) {v : Plane} {radius : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame v radius I.U) (T : Set Edge) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) :
    Measurable[spatialSigma I] (World.road R T w r z) := by
  let : MeasurableSpace I.Ω := spatialSigma I
  let := I.U.sampleMeasurable
  have hr := (P1.measurable_road_rule_iff R.rule).mpr R.measurable_rule
  have hz : Measurable (Shape.shift z) := by
    rw [show Shape.shift z = (fun ω : Config => ω ∘ Bridge.edgeShift z) from
      funext (Shape.shift_apply z)]
    exact measurable_pi_iff.mpr fun e => measurable_pi_apply (Bridge.edgeShift z e)
  have hs : Measurable[spatialSigma I] (fun ω => (World.seeds r ω) ∘ I.U.shift z) :=
    measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (I.U.shift z i)).comp (measurable_seeds_spatial I r)
  exact P1.measurable_translateRoad.comp
    ((hr.comp ((hz.comp (measurable_environment_spatial I T w)).prodMk hs)).prodMk
      (measurable_const (a := z)))

theorem measurable_worldPeriodDefect_spatial (I : Run P p S) {v : Plane} {radius : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame v radius I.U)
    {h : Plane →L[ℝ] ℝ} {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hB : Calibration.IsCalibration P h B)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (k : ℤ) :
    Measurable[spatialSigma I] (worldPeriodDefect I R B T w r z k) := by
  let : MeasurableSpace I.Ω := spatialSigma I
  let env := World.environment (U := I.U) (d := I.periods) (m := I.plan.phaseSize) T w
  let road := World.road R T w r z
  have he := measurable_environment_spatial I T w
  have hR := measurable_road_spatial I R T w r z
  have hu := Primary.measurable_cutParameter_int hR (measurable_const (a := k))
  have hv := Primary.measurable_cutParameter_succ hR (measurable_const (a := k))
  have hc := Primary.measurable_rawOccurrenceCost (0 : Plane →L[ℝ] ℝ) he hR hu hv
  have hp := (measurable_occurrencePotential hB he (measurable_subtype_coe.comp hR) hv).sub
    (measurable_occurrencePotential hB he (measurable_subtype_coe.comp hR) hu)
  have heq : worldPeriodDefect I R B T w r z k = fun ω =>
      P2.rawOccurrenceCost (0 : Plane →L[ℝ] ℝ) (env ω) (road ω)
        (cutParameter (road ω) k) (cutParameter (road ω) ((k : ℝ) + 1)) -
      (occurrencePotential B (env ω) (road ω) (cutParameter (road ω) ((k : ℝ) + 1)) -
        occurrencePotential B (env ω) (road ω) (cutParameter (road ω) k)) := by
    funext ω
    rw [P2.rawOccurrenceCost_eq _ _ _ (monotone_cutParameter _ (by linarith))]
    simp only [worldPeriodDefect, intervalDefect,
      zero_apply, sub_zero, env, road]
  rw [heq]
  exact hc.sub hp

theorem condExp_worldPeriodDefect_phase (I : Run P p S)
    {v : Plane} {radius : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame v radius I.U)
    {h : Plane →L[ℝ] ℝ} {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hB : Calibration.IsCalibration P h B)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (k : ℤ) :
    (I.Q F)[worldPeriodDefect I R B T w r z k | Fields.phaseSigma (I := I)] =ᵐ[I.Q F]
      fun _ => ∫ ω, worldPeriodDefect I R B T w r z k ω ∂I.Q F :=
  condExp_indep_eq (observation_le I _) (observation_le I _)
    (measurable_worldPeriodDefect_spatial I R hB T w r z k).stronglyMeasurable
    (indep_spatial_phase I)

/-- A phase may select both the translated seed copy and its lattice start.
The expected defect still equals the original rule's period-zero mean. -/
theorem integral_selected_worldPeriodDefect (hPF : IsIIDWeights P F) (I : Run P p S)
    {v : Plane} {radius : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame v radius I.U)
    {h : Plane →L[ℝ] ℝ} {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hB : Calibration.IsCalibration P h B) (T : Set Edge) (w : WorldKey)
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : A → RoadCopy I.periods I.plan.phaseSize) (z : A → ℤ × ℤ) (k : ℤ)
    (φ : I.Ω → A) (hφ : Measurable[Fields.phaseSigma (I := I)] φ) :
    (∫ ω, worldPeriodDefect I R B T w (r (φ ω)) (z (φ ω)) k ω ∂I.Q F) ≤
      letI := I.U.sampleMeasurable
      ∫ q, signedPeriod h R q 0 ∂P.prod (Measure.infinitePi I.U.law) := by
  apply integral_finite_selection_le (I.Q F) (observation_le I _)
    (fun a => worldPeriodDefect I R B T w (r a) (z a) k)
    (fun a => integrable_worldPeriodDefect hPF I R hB T w (r a) (z a) k) φ hφ
    (fun a => condExp_worldPeriodDefect_phase I R hB T w (r a) (z a) k)
  intro a
  exact (integral_worldPeriodDefect hPF I R hB T w (r a) (z a) k).le

/-- The actual randomly phased wall period, with its own completed environment. -/
def wallPeriodDefect (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
    (I : Run P p S) (w : WorldKey) (j k : ℤ) (ω : I.Ω) : ℝ :=
  intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f) (Gauges.environment I w ω)
    (Links.wall I w j ω) (cutParameter (Links.wall I w j ω) k)
    (cutParameter (Links.wall I w j ω) ((k : ℝ) + 1))

theorem integral_wallPeriodDefect_le (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
    (I : Run P p S) (w : WorldKey) (j k : ℤ) :
    (∫ ω, wallPeriodDefect hPF hp hMoment hμ I w j k ω ∂I.Q F) ≤ I.β := by
  let r := Gauges.wallCopy I w j
  let z (a : Fin (I.plan.phaseSize : ℕ)) := Gauges.nominalOrigin I r +
    Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a
  let seed (a : Fin (I.plan.phaseSize : ℕ)) := Gauges.seedCopy I r (z a)
  have hφ := measurable_phase_phaseSigma I r
  have hw : Gauges.inputWorld I w r = w := inputWorld_wallCopy I w j
  cases hr : r.2 with
  | inl q =>
    have hb := integral_selected_worldPeriodDefect hPF I I.roads.2.1
      (Gauges.calibration_spec hPF hp hMoment hμ I.f) (Gauges.retained I w) w
      seed z k (Gauges.phase I r) hφ
    have heq : wallPeriodDefect hPF hp hMoment hμ I w j k = fun ω =>
        worldPeriodDefect I I.roads.2.1 (Gauges.calibration hPF hp hMoment hμ I.f)
          (Gauges.retained I w) w (seed (Gauges.phase I r ω)) (z (Gauges.phase I r ω)) k ω := by
      funext ω
      simp only [wallPeriodDefect, Links.wall, Gauges.road, Gauges.roadAtPhase,
        ← show r = Gauges.wallCopy I w j from rfl, hr, hw]
      rfl
    rw [heq]
    exact hb.trans (integral_inputRoad_signedPeriod_le I 0)
  | inr q =>
    have hb := integral_selected_worldPeriodDefect hPF I I.roads.2.2
      (Gauges.calibration_spec hPF hp hMoment hμ I.f) (Gauges.retained I w) w
      seed z k (Gauges.phase I r) hφ
    have heq : wallPeriodDefect hPF hp hMoment hμ I w j k = fun ω =>
        worldPeriodDefect I I.roads.2.2 (Gauges.calibration hPF hp hMoment hμ I.f)
          (Gauges.retained I w) w (seed (Gauges.phase I r ω)) (z (Gauges.phase I r ω)) k ω := by
      funext ω
      simp only [wallPeriodDefect, Links.wall, Gauges.road, Gauges.roadAtPhase,
        ← show r = Gauges.wallCopy I w j from rfl, hr, hw]
      rfl
    rw [heq]
    exact hb.trans (integral_inputRoad_signedPeriod_le I 1)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
