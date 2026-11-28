/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RoadMoments
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.GaugeIncrement
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Measurable
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessEnvelope
public import AhlbergHoffman.Strict.R415.Closure.Defs.Corridors
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessCopies
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessGauge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessUAgree
import Mathlib.Tactic

/-! # Integrability of the corridor endpoint term

At a phase template the access roads are world roads with a fixed displacement
(`road_template`), so their complete periods are integrable and they track their nominal lines
almost surely. A corridor meeting index has its clock in the meeting window, or is the index `0`, whose clock
lies in `[0, 1]` under tracking (`ae_abs_clock_meet_fst_le`, `ae_abs_clock_meet_snd_le`). The phased
gauges at a template are integrable (`integrable_phasedGauge_template`). The moment lemmas of
`RoadMoments` then make each part of the endpoint term integrable (`integrable_endpoint`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

section Template

variable (I : Run P p S) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (o : Fin 2)
  (ℓ : RoadLabel)

theorem road_template (ω₀ ω : I.Ω) :
    RealizedAccess.road I o ℓ (withPhases I π ω) =
      World.road (Recipes.Integrator.LocalComparison.inputRoad I
          (Gauges.copyOrientation I (RealizedAccess.copy I o ℓ)))
        (Gauges.retained I (RealizedAccess.world o)) (RealizedAccess.world o)
        (Gauges.seedCopy I (RealizedAccess.copy I o ℓ)
          (Gauges.displacement I (RealizedAccess.copy I o ℓ) (withPhases I π ω₀)))
        (Gauges.displacement I (RealizedAccess.copy I o ℓ) (withPhases I π ω₀)) ω := by
  have hph : Gauges.phase I (RealizedAccess.copy I o ℓ) (withPhases I π ω) =
      Gauges.phase I (RealizedAccess.copy I o ℓ) (withPhases I π ω₀) :=
    PilotReplacement.phase_congr I _ rfl
  have hiw : Gauges.inputWorld I (RealizedAccess.world o) (RealizedAccess.copy I o ℓ) =
      RealizedAccess.world o := by
    have h := Recipes.Integrator.LocalComparison.inputWorld_self I (RealizedAccess.copy I o ℓ)
    rwa [copy_world] at h
  rw [road_eq_roadAtPhase, hph, roadAtPhase_withPhases I π (copy_world I o ℓ), roadAtPhase_eq_world, hiw]
  rfl

theorem measurable_road_template : Measurable (fun ω => RealizedAccess.road I o ℓ (withPhases I π ω)) :=
  (measurable_road' I o ℓ).comp (measurable_withPhases I π)

theorem measurable_environment_template :
    Measurable (fun ω => RealizedAccess.environment I o (withPhases I π ω)) :=
  (World.measurable_environment _ _).comp (measurable_withPhases I π)

theorem norm_displacement_le (ω : I.Ω) :
    ‖toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) ω)‖ ≤
      ∑ a : Fin (I.plan.phaseSize : ℕ), ‖toPlane (Gauges.nominalOrigin I (RealizedAccess.copy I o ℓ) +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I (RealizedAccess.copy I o ℓ))) a)‖ :=
  Finset.single_le_sum (f := fun a : Fin (I.plan.phaseSize : ℕ) =>
    ‖toPlane (Gauges.nominalOrigin I (RealizedAccess.copy I o ℓ) +
      Gauges.offsetVector I (I.periods (Gauges.copyOrientation I (RealizedAccess.copy I o ℓ))) a)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

theorem integrable_periodCost_template (hPF : IsIIDWeights P F) (i : ℤ) :
    Integrable (fun ω => roadPeriodCost (RealizedAccess.environment I o (withPhases I π ω))
      (RealizedAccess.road I o ℓ (withPhases I π ω)) i) (I.Q F) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (I.Q F)
  refine (Recipes.Integrator.LinkCoding.integrable_world_roadPeriodCost hPF I
    (Recipes.Integrator.LocalComparison.inputRoad I
      (Gauges.copyOrientation I (RealizedAccess.copy I o ℓ)))
    (Gauges.retained I (RealizedAccess.world o)) (RealizedAccess.world o)
    (Gauges.seedCopy I (RealizedAccess.copy I o ℓ)
      (Gauges.displacement I (RealizedAccess.copy I o ℓ) (withPhases I π ω₀)))
    (Gauges.displacement I (RealizedAccess.copy I o ℓ) (withPhases I π ω₀)) i).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  beta_reduce
  rw [road_template I π o ℓ ω₀ ω]
  rfl

theorem ae_tracking_template (hPF : IsIIDWeights P F) :
    ∀ᵐ ω ∂I.Q F, ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
      (walkPoint (RealizedAccess.road I o ℓ (withPhases I π ω)) u -
        toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) (withPhases I π ω))) -
        (RealizedAccess.road I o ℓ (withPhases I π ω)).1.2 u •
          Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ))‖ ≤
      (I.plan.g.s : ℝ) / 1000 := by
  have h := ae_all_iff.mpr (fun a => Recipes.Integrator.ae_roadAtPhase_tracking hPF I
    (RealizedAccess.world o) (RealizedAccess.copy I o ℓ) a)
  filter_upwards [h] with ω hω
  have h2 := hω (Gauges.phase I (RealizedAccess.copy I o ℓ) (withPhases I π ω))
  rw [← roadAtPhase_withPhases I π (copy_world I o ℓ)] at h2
  exact h2

/-- Under tracking and fineness the clock of index `0` lies in `[0, 1]`. -/
theorem abs_clock_zero_le_of_track (hfine : Fine I) (ω : I.Ω)
    (htr : ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
      (walkPoint (RealizedAccess.road I o ℓ (withPhases I π ω)) u -
        toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) (withPhases I π ω))) -
        (RealizedAccess.road I o ℓ (withPhases I π ω)).1.2 u •
          Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ))‖ ≤
      (I.plan.g.s : ℝ) / 1000) :
    |(RealizedAccess.road I o ℓ (withPhases I π ω)).1.2 0| ≤ 1 := by
  set Rd := RealizedAccess.road I o ℓ (withPhases I π ω)
  have htc : ∀ u i, |meshV I o (walkPoint Rd u) i -
      meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) (withPhases I π ω))) i -
        Rd.1.2 u * (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) i| ≤ 1 / 10 := fun u i =>
    (tracking_components I o Rd _ _ (labAxis ℓ) (comparisonFrame_copyDirection I o ℓ) _ htr u i).trans
      (twice_tracking_radius_le I)
  have hax : ∀ u, |meshV I o (walkPoint Rd u) (labAxis ℓ) -
      meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ)
        (withPhases I π ω))) (labAxis ℓ) - Rd.1.2 u| ≤ 1 / 10 := by
    intro u
    simpa only [Pi.single_eq_same, mul_one] using htc u (labAxis ℓ)
  have h1 := clock_le_of_track I hfine o hax (u := -1) (v := 0) (by norm_num) (by norm_num)
  have hneg : Rd.1.2 (-1) < 0 := Rd.2.2.2.2.2.2.1
  have hpos : (0 : ℝ) ≤ Rd.1.2 0 := Rd.2.2.2.2.2.2.2
  rw [abs_le]
  constructor <;> linarith

end Template

/-! ### Meeting clocks -/

theorem ae_abs_clock_meet_fst_le (hPF : IsIIDWeights P F) (I : Run P p S) (hfine : Fine I)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (o : Fin 2) (ℓ ℓ' : RoadLabel)
    (a b : I.Ω → ℝ) (A₀ : ℝ) (ha : ∀ ω, |a ω| ≤ A₀) :
    ∀ᵐ ω ∂I.Q F, |(RealizedAccess.road I o ℓ (withPhases I π ω)).1.2
      ((Recipes.Primary.meetPair (RealizedAccess.road I o ℓ (withPhases I π ω))
        (RealizedAccess.road I o ℓ' (withPhases I π ω)) (a ω - 4) (a ω + 4) (b ω - 4) (b ω + 4)).1 : ℝ)| ≤
        A₀ + 5 := by
  filter_upwards [ae_tracking_template I π o ℓ hPF] with ω hω
  have hA := abs_le.mp (ha ω)
  by_cases h : ∃ i j, P1.windowMeeting (a ω - 4) (a ω + 4) (b ω - 4) (b ω + 4)
      (RealizedAccess.road I o ℓ (withPhases I π ω), RealizedAccess.road I o ℓ' (withPhases I π ω)) i j
  · obtain ⟨h1, h2, -⟩ := Recipes.Primary.meetPair_spec h
    rw [abs_le]
    constructor <;> linarith
  · have h0 : Recipes.Primary.meetPair (RealizedAccess.road I o ℓ (withPhases I π ω))
        (RealizedAccess.road I o ℓ' (withPhases I π ω)) (a ω - 4) (a ω + 4) (b ω - 4) (b ω + 4) =
        (0, 0) := by
      unfold Recipes.Primary.meetPair
      simp only [h, dite_false]
    rw [h0]
    have hz := abs_clock_zero_le_of_track I π o ℓ hfine ω hω
    have hA0 : 0 ≤ A₀ := (abs_nonneg _).trans (ha ω)
    simp only [Int.cast_zero]
    linarith

theorem ae_abs_clock_meet_snd_le (hPF : IsIIDWeights P F) (I : Run P p S) (hfine : Fine I)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (o : Fin 2) (ℓ ℓ' : RoadLabel)
    (a b : I.Ω → ℝ) (B₀ : ℝ) (hb : ∀ ω, |b ω| ≤ B₀) :
    ∀ᵐ ω ∂I.Q F, |(RealizedAccess.road I o ℓ' (withPhases I π ω)).1.2
      ((Recipes.Primary.meetPair (RealizedAccess.road I o ℓ (withPhases I π ω))
        (RealizedAccess.road I o ℓ' (withPhases I π ω)) (a ω - 4) (a ω + 4) (b ω - 4) (b ω + 4)).2 : ℝ)| ≤
        B₀ + 5 := by
  filter_upwards [ae_tracking_template I π o ℓ' hPF] with ω hω
  have hB := abs_le.mp (hb ω)
  by_cases h : ∃ i j, P1.windowMeeting (a ω - 4) (a ω + 4) (b ω - 4) (b ω + 4)
      (RealizedAccess.road I o ℓ (withPhases I π ω), RealizedAccess.road I o ℓ' (withPhases I π ω)) i j
  · obtain ⟨-, -, h3, h4, -⟩ := Recipes.Primary.meetPair_spec h
    rw [abs_le]
    constructor <;> linarith
  · have h0 : Recipes.Primary.meetPair (RealizedAccess.road I o ℓ (withPhases I π ω))
        (RealizedAccess.road I o ℓ' (withPhases I π ω)) (a ω - 4) (a ω + 4) (b ω - 4) (b ω + 4) =
        (0, 0) := by
      unfold Recipes.Primary.meetPair
      simp only [h, dite_false]
    rw [h0]
    have hz := abs_clock_zero_le_of_track I π o ℓ' hfine ω hω
    have hB0 : 0 ≤ B₀ := (abs_nonneg _).trans (hb ω)
    simp only [Int.cast_zero]
    linarith

/-! ### Phased gauges at a template -/

section Gauged

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem integrable_phasedGauge_template (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (l : I.Λ) :
    Integrable (fun ω => phasedGauge hPF hp hMoment hμ I l (withPhases I π ω)) (I.Q F) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (I.Q F)
  have h : (fun ω => phasedGauge hPF hp hMoment hμ I l (withPhases I π ω)) =
      fun ω => (∑ a, meshTermT hPF hp hMoment hμ I π ω₀ l a ω) / (I.plan.phaseSize : ℝ) :=
    funext (phasedGauge_withPhases_eq hPF hp hMoment hμ I π ω₀ l)
  rw [h]
  refine (integrable_finsetSum _ fun a _ => ?_).div_const _
  unfold meshTermT
  refine ((integrable_const _).add ?_).sub (integrable_const _)
  exact integrable_signedKernel (World.coordinateLaw I.U I.periods I.plan.phaseSize F) _
    ((integrable_potential_withPhases hPF hp hMoment hμ I π l).sub
      (integrable_potential_withPhases hPF hp hMoment hμ I π _))

end Gauged

/-! ### The endpoint term -/

theorem abs_centerLevel_template_le (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (o : Fin 2) (ℓ : RoadLabel) (c : ℤ × ℤ)
    (ω₀ ω : I.Ω) :
    |RealizedAccess.centerLevel I o ℓ c (withPhases I π ω) - 1 / 2| ≤
      |RealizedAccess.centerLevel I o ℓ c (withPhases I π ω₀) - 1 / 2| := by
  rw [centerLevel_congr I o ℓ c (x := withPhases I π ω) (x' := withPhases I π ω₀)
    (PilotReplacement.phase_congr I _ rfl)]

theorem measurable_meet_template (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (o : Fin 2) (ℓ ℓ' : RoadLabel) (c : ℤ × ℤ) :
    Measurable (fun ω => Recipes.Primary.meetPair (RealizedAccess.road I o ℓ (withPhases I π ω))
      (RealizedAccess.road I o ℓ' (withPhases I π ω))
      (RealizedAccess.centerLevel I o ℓ c (withPhases I π ω) - 1 / 2 - 4)
      (RealizedAccess.centerLevel I o ℓ c (withPhases I π ω) - 1 / 2 + 4)
      (RealizedAccess.centerLevel I o ℓ' c (withPhases I π ω) - 1 / 2 - 4)
      (RealizedAccess.centerLevel I o ℓ' c (withPhases I π ω) - 1 / 2 + 4)) := by
  have ha := ((measurable_centerLevel I o ℓ c).comp (measurable_withPhases I π)).sub_const (1 / 2)
  have hb := ((measurable_centerLevel I o ℓ' c).comp (measurable_withPhases I π)).sub_const (1 / 2)
  exact Recipes.Primary.measurable_meetPair (measurable_road_template I π o ℓ)
    (measurable_road_template I π o ℓ') (ha.sub_const 4) (ha.add_const 4) (hb.sub_const 4)
    (hb.add_const 4)

section Endpoint

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The corridor endpoint term is integrable.** -/
theorem integrable_endpoint (I : Run P p S) (hfine : Fine I) (o : Fin 2) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (L : ℝ)
    (x : P4.Plane) :
    Integrable (RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x) (I.Q F) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (I.Q F)
  -- the meeting index of the `A`-corridor `k` with the `B`-corridor `l`
  let lA (k : ℤ) := RealizedAccess.corridorLabel Sp v 0 k
  let lB (l : ℤ) := RealizedAccess.corridorLabel Sp v 1 l
  let cc (k l : ℤ) : ℤ × ℤ := ((lB l).index, (lA k).index)
  let meet (k l : ℤ) (ω : I.Ω) := Recipes.Primary.meetPair
    (RealizedAccess.road I o (lA k) (withPhases I π ω)) (RealizedAccess.road I o (lB l) (withPhases I π ω))
    (RealizedAccess.centerLevel I o (lA k) (cc k l) (withPhases I π ω) - 1 / 2 - 4)
    (RealizedAccess.centerLevel I o (lA k) (cc k l) (withPhases I π ω) - 1 / 2 + 4)
    (RealizedAccess.centerLevel I o (lB l) (cc k l) (withPhases I π ω) - 1 / 2 - 4)
    (RealizedAccess.centerLevel I o (lB l) (cc k l) (withPhases I π ω) - 1 / 2 + 4)
  have hmeet (k l : ℤ) : Measurable (meet k l) := measurable_meet_template I π o (lA k) (lB l) (cc k l)
  have hcast : Measurable (fun i : ℤ => (i : ℝ)) := measurable_of_countable _
  have huA (k l : ℤ) : Measurable (fun ω => ((meet k l ω).1 : ℝ)) :=
    hcast.comp (measurable_fst.comp (hmeet k l))
  have huB (k l : ℤ) : Measurable (fun ω => ((meet k l ω).2 : ℝ)) :=
    hcast.comp (measurable_snd.comp (hmeet k l))
  -- clock bounds
  let MA (k l : ℤ) : ℕ :=
    ⌈|RealizedAccess.centerLevel I o (lA k) (cc k l) (withPhases I π ω₀) - 1 / 2| + 5⌉₊
  let MB (k l : ℤ) : ℕ :=
    ⌈|RealizedAccess.centerLevel I o (lB l) (cc k l) (withPhases I π ω₀) - 1 / 2| + 5⌉₊
  have hbA (k l : ℤ) : ∀ᵐ ω ∂I.Q F,
      |(RealizedAccess.road I o (lA k) (withPhases I π ω)).1.2 ((meet k l ω).1 : ℝ)| ≤ (MA k l : ℝ) := by
    have h := ae_abs_clock_meet_fst_le hPF I hfine π o (lA k) (lB l)
      (fun ω => RealizedAccess.centerLevel I o (lA k) (cc k l) (withPhases I π ω) - 1 / 2)
      (fun ω => RealizedAccess.centerLevel I o (lB l) (cc k l) (withPhases I π ω) - 1 / 2) _
      (abs_centerLevel_template_le I π o (lA k) (cc k l) ω₀)
    filter_upwards [h] with ω hω
    exact hω.trans (Nat.le_ceil _)
  have hbB (k l : ℤ) : ∀ᵐ ω ∂I.Q F,
      |(RealizedAccess.road I o (lB l) (withPhases I π ω)).1.2 ((meet k l ω).2 : ℝ)| ≤ (MB k l : ℝ) := by
    have h := ae_abs_clock_meet_snd_le hPF I hfine π o (lA k) (lB l)
      (fun ω => RealizedAccess.centerLevel I o (lA k) (cc k l) (withPhases I π ω) - 1 / 2)
      (fun ω => RealizedAccess.centerLevel I o (lB l) (cc k l) (withPhases I π ω) - 1 / 2) _
      (abs_centerLevel_template_le I π o (lB l) (cc k l) ω₀)
    filter_upwards [h] with ω hω
    exact hω.trans (Nat.le_ceil _)
  -- the parts
  have iPot (k l : ℤ) := integrable_occurrencePotential_of_clock_bound hPF hp hMoment hμ I
    (RealizedAccess.world o) (measurable_road_template I π o (lA k))
    (fun ω => norm_displacement_le I o (lA k) (withPhases I π ω))
    (ae_tracking_template I π o (lA k) hPF) (huA k l) (MA k l) (hbA k l)
  have iForm (k l : ℤ) := integrable_form_of_clock_bound_ae I (measurable_road_template I π o (lA k))
    (fun ω => norm_displacement_le I o (lA k) (withPhases I π ω))
    (ae_tracking_template I π o (lA k) hPF) I.f.h (huA k l) (MA k l) (hbA k l)
  have iGA (k l : ℤ) := integrable_interpolatedGauge_of_clock_bound_ae I
    (measurable_road_template I π o (lA k)) (measurable_environment_template I π o)
    (integrable_periodCost_template I π o (lA k) hPF)
    (fun ω => norm_displacement_le I o (lA k) (withPhases I π ω))
    (ae_tracking_template I π o (lA k) hPF) I.f.h
    (fun j ω => RealizedAccess.markedGauge hPF hp hMoment hμ I o (lA k) (withPhases I π ω) j)
    (fun j => (Proofs.PilotPrimary.measurable_phasedGauge hPF hp hMoment hμ I _).comp
      (measurable_withPhases I π))
    (fun j => integrable_phasedGauge_template hPF hp hMoment hμ I π _) (huA k l) (MA k l) (hbA k l)
  have iGB (k l : ℤ) := integrable_interpolatedGauge_of_clock_bound_ae I
    (measurable_road_template I π o (lB l)) (measurable_environment_template I π o)
    (integrable_periodCost_template I π o (lB l) hPF)
    (fun ω => norm_displacement_le I o (lB l) (withPhases I π ω))
    (ae_tracking_template I π o (lB l) hPF) I.f.h
    (fun j ω => RealizedAccess.markedGauge hPF hp hMoment hμ I o (lB l) (withPhases I π ω) j)
    (fun j => (Proofs.PilotPrimary.measurable_phasedGauge hPF hp hMoment hμ I _).comp
      (measurable_withPhases I π))
    (fun j => integrable_phasedGauge_template hPF hp hMoment hμ I π _) (huB k l) (MB k l) (hbB k l)
  set k₁ := squareLow L x
  set k₂ := squareHigh L x
  refine (((((iPot k₂.1 k₂.2).sub (iPot k₁.1 k₁.2)).sub ((iForm k₂.1 k₂.2).sub (iForm k₁.1 k₁.2))).sub
    (iGB k₂.1 k₂.2)).add (iGA k₁.1 k₁.2)).neg.div_const I.β |>.congr ?_
  filter_upwards [] with ω
  simp only [RealizedAccess.endpoint, RealizedAccess.corridorGrid, CorridorGrid.pt,
    CorridorGrid.startGauge, CorridorGrid.endGauge, Calibration.graphIncrement,
    Roads.graphPotential_walkPointGraph, map_sub, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  rfl

end Endpoint

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
