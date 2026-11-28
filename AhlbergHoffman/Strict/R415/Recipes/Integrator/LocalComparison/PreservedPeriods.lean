/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.RawPeriods
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PhaseSteps

/-! # The preserved branch of the actual road recipe

The comparison calibration and original road use their actual completions
on `I.Ω`. Exact phase displacements put every traversed edge in the retained
tracking tube; joint covariance supplies equality of cut means.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem roadAtPhase_eq_raw (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) :
    let z := Gauges.nominalOrigin I r + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a
    Gauges.roadAtPhase I w r a = World.road (inputRoad I (Gauges.copyOrientation I r))
      (Gauges.retained I (Gauges.inputWorld I w r)) (Gauges.inputWorld I w r)
      (Gauges.seedCopy I r z) z := by
  rcases r with ⟨t, q | q⟩ <;> rfl

theorem inputWorld_of_preserved (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize)
    (hsub : Gauges.trackingEdges I r ⊆ Gauges.retained I r.1.1 ∩ Gauges.retained I w) :
    Gauges.inputWorld I w r = r.1.1 := by
  simp only [Gauges.inputWorld, hsub, ite_true]

theorem roadAtPhase_preserved (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ))
    (hsub : Gauges.trackingEdges I r ⊆ Gauges.retained I r.1.1 ∩ Gauges.retained I w) :
    Gauges.roadAtPhase I w r a = Gauges.roadAtPhase I r.1.1 r a := by
  dsimp only [Gauges.roadAtPhase]
  rw [inputWorld_of_preserved I w r hsub, inputWorld_self]

include F in
theorem ae_phase_edges_mem_trackingEdges (hPF : IsIIDWeights P F) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, ∀ j : ℤ,
      let R := Gauges.roadAtPhase I r.1.1 r a ω
      (⟨s(R.1.1 j, R.1.1 (j+1)), R.2.1 j⟩ : Edge) ∈ Gauges.trackingEdges I r := by
  filter_upwards [Recipes.Integrator.ae_roadAtPhase_tracking hPF I r.1.1 r a] with ω hω
  intro j R
  refine ⟨R.1.1 j, R.1.1 (j+1), rfl, R.1.2 j + Gauges.phaseFraction I a, 0, ?_⟩
  have hd : (if Gauges.copyOrientation I r = 0 then directionA I.plan.g else directionB I.plan.g) =
      direction I (Gauges.copyOrientation I r) := copyDirection_eq I r
  simp only [show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, one_smul,
    zero_smul, add_zero, hd]
  have hz := scaled_offsetVector I hdiv (Gauges.copyOrientation I r) a
  have he : (1 / (I.n : ℝ)) • (toPlane (R.1.1 j) - toPlane (Gauges.nominalOrigin I r)) -
      (R.1.2 j + Gauges.phaseFraction I a) • direction I (Gauges.copyOrientation I r) =
      (1 / (I.n : ℝ)) • (toPlane (R.1.1 j) - toPlane (Gauges.nominalOrigin I r +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a)) -
        R.1.2 j • direction I (Gauges.copyOrientation I r) := by
    simp only [R418.toPlane_add, smul_sub, smul_add, hz, add_smul]
    module
  rw [he]
  simpa only [P1.walkPoint_int, copyDirection_eq] using hω (j : ℝ)

theorem ae_preserved_weights_eq (hPF : IsIIDWeights P F) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ))
    (hsub : Gauges.trackingEdges I r ⊆ Gauges.retained I r.1.1 ∩ Gauges.retained I w) :
    ∀ᵐ ω ∂I.Q F, ∀ j : ℤ,
      let R := Gauges.roadAtPhase I r.1.1 r a ω
      Gauges.environment I w ω ⟨s(R.1.1 j, R.1.1 (j+1)), R.2.1 j⟩ =
        Gauges.environment I r.1.1 ω ⟨s(R.1.1 j, R.1.1 (j+1)), R.2.1 j⟩ := by
  filter_upwards [ae_phase_edges_mem_trackingEdges hPF I hdiv r a] with ω hω
  intro j R
  have he := hsub (hω j)
  exact (World.environment_retained _ _ ω he.2).trans
    (World.environment_retained _ _ ω he.1).symm

theorem ae_preserved_periodCost_eq (hPF : IsIIDWeights P F) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ))
    (hsub : Gauges.trackingEdges I r ⊆ Gauges.retained I r.1.1 ∩ Gauges.retained I w) :
    ∀ᵐ ω ∂I.Q F, ∀ k : ℤ,
      roadPeriodCost (Gauges.environment I w ω) (Gauges.roadAtPhase I r.1.1 r a ω) k =
        roadPeriodCost (Gauges.environment I r.1.1 ω) (Gauges.roadAtPhase I r.1.1 r a ω) k := by
  filter_upwards [ae_preserved_weights_eq hPF I hdiv w r a hsub] with ω hω
  intro k
  unfold roadPeriodCost
  apply Finset.sum_congr rfl
  intro j _
  rw [hω j]

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

def preservedCutPotential (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) (t : ℝ) : I.Ω → ℝ :=
  centeredOccurrence hPF hp hMoment hμ I w (Gauges.roadAtPhase I r.1.1 r a)
    (fun ω => cutParameter (Gauges.roadAtPhase I r.1.1 r a ω) t)

theorem preservedCutPotential_eq_world (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) (t : ℝ) :
    let z := Gauges.nominalOrigin I r + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a
    preservedCutPotential hPF hp hMoment hμ I w r a t =
      worldCutPotential hPF hp hMoment hμ I (inputRoad I (Gauges.copyOrientation I r))
        (Gauges.retained I r.1.1) r.1.1 w (Gauges.seedCopy I r z) z t := by
  dsimp only [preservedCutPotential, worldCutPotential]
  rw [roadAtPhase_self]

theorem integrable_preservedCutPotential (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) (t : ℝ) :
    Integrable (preservedCutPotential hPF hp hMoment hμ I w r a t) (I.Q F) := by
  rw [preservedCutPotential_eq_world]
  exact integrable_worldCutPotential hPF hp hMoment hμ I _ _ _ _ _ _ _

theorem integral_preservedCutPotential_eq_zeroCut (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ))
    (hsub : Gauges.trackingEdges I r ⊆ Gauges.retained I r.1.1 ∩ Gauges.retained I w) (k : ℤ) :
    (∫ ω, preservedCutPotential hPF hp hMoment hμ I w r a k ω ∂I.Q F) =
      ∫ ω, preservedCutPotential hPF hp hMoment hμ I w r a 0 ω ∂I.Q F := by
  rw [preservedCutPotential_eq_world, preservedCutPotential_eq_world]
  let z := Gauges.nominalOrigin I r + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a
  let δ := k • I.periods (Gauges.copyOrientation I r)
  have hδ : toPlane δ = (I.n : ℝ) • ((k : ℝ) • direction I (Gauges.copyOrientation I r)) := by
    rw [R418.toPlane_zsmul, toPlane_periods, smul_comm]
  have hr := copyShift_fixed_period I (Gauges.seedCopy I r z) k
  rw [copyOrientation_seedCopy] at hr
  exact integral_worldCutPotential_eq_zeroCut hPF hp hMoment hμ I _ _ _ _ _ z δ k hδ
    (retained_period_invariant_of_trackingEdges hPF I r r.1.1 (hsub.trans inter_subset_left) k)
    (retained_period_invariant_of_trackingEdges hPF I r w (hsub.trans inter_subset_right) k) hr

/-- Calibration defect of a complete marked period in the actual comparison
world, for either branch of `Gauges.inputWorld`. -/
def phasePeriodDefect (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ))
    (k : ℤ) (ω : I.Ω) : ℝ :=
  let R := Gauges.roadAtPhase I w r a ω
  intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f) (Gauges.environment I w ω) R
    (cutParameter R k) (cutParameter R (k+1))

theorem phasePeriodDefect_eq_cost (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ))
    (k : ℤ) (ω : I.Ω) :
    let R := Gauges.roadAtPhase I w r a ω
    let B := Gauges.calibration hPF hp hMoment hμ I.f
    phasePeriodDefect hPF hp hMoment hμ I w r a k ω =
      roadPeriodCost (Gauges.environment I w ω) R k -
        (occurrencePotential B (Gauges.environment I w ω) R (cutParameter R (k+1)) -
          occurrencePotential B (Gauges.environment I w ω) R (cutParameter R k)) := rfl

theorem ae_phasePeriodDefect_eq_preserved (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ))
    (hsub : Gauges.trackingEdges I r ⊆ Gauges.retained I r.1.1 ∩ Gauges.retained I w) :
    let z := Gauges.nominalOrigin I r + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a
    ∀ᵐ ω ∂I.Q F, ∀ k : ℤ, phasePeriodDefect hPF hp hMoment hμ I w r a k ω =
      rawSignedPeriod I (inputRoad I (Gauges.copyOrientation I r)) (Gauges.retained I r.1.1)
        r.1.1 (Gauges.seedCopy I r z) z k ω -
          preservedCutPotential hPF hp hMoment hμ I w r a (k+1 : ℤ) ω +
            preservedCutPotential hPF hp hMoment hμ I w r a k ω := by
  intro z
  filter_upwards [ae_preserved_periodCost_eq hPF I hdiv w r a hsub] with ω hω
  intro k
  rw [phasePeriodDefect_eq_cost, roadAtPhase_preserved I w r a hsub, hω k]
  simp only [rawSignedPeriod, preservedCutPotential, centeredOccurrence,
    roadAtPhase_self, Gauges.environment, map_sub, Int.cast_add, Int.cast_one]
  dsimp only [z]
  ring

theorem phasePeriodDefect_eq_world_of_not_preserved (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ))
    (hsub : ¬ Gauges.trackingEdges I r ⊆ Gauges.retained I r.1.1 ∩ Gauges.retained I w)
    (k : ℤ) :
    let z := Gauges.nominalOrigin I r + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a
    phasePeriodDefect hPF hp hMoment hμ I w r a k =
      worldPeriodDefect I (inputRoad I (Gauges.copyOrientation I r))
        (Gauges.calibration hPF hp hMoment hμ I.f) (Gauges.retained I w) w
        (Gauges.seedCopy I r z) z k := by
  have hw : Gauges.inputWorld I w r = w := by simp only [Gauges.inputWorld, hsub, ite_false]
  funext ω
  unfold phasePeriodDefect worldPeriodDefect
  rw [roadAtPhase_eq_raw, hw]
  rfl

/-- Complete-period moment bound for EVERY actual copy, comparison world
and fixed phase. Preserved completions are handled by joint covariance. -/
theorem phasePeriodDefect_moments (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) :
    Integrable (phasePeriodDefect hPF hp hMoment hμ I w r a k) (I.Q F) ∧
      (∫ ω, phasePeriodDefect hPF hp hMoment hμ I w r a k ω ∂I.Q F) ≤ I.β := by
  by_cases hsub : Gauges.trackingEdges I r ⊆ Gauges.retained I r.1.1 ∩ Gauges.retained I w
  · let z := Gauges.nominalOrigin I r + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a
    have he : ∀ᵐ ω ∂I.Q F, phasePeriodDefect hPF hp hMoment hμ I w r a k ω =
        rawSignedPeriod I (inputRoad I (Gauges.copyOrientation I r)) (Gauges.retained I r.1.1)
          r.1.1 (Gauges.seedCopy I r z) z k ω -
          preservedCutPotential hPF hp hMoment hμ I w r a (k+1 : ℤ) ω +
          preservedCutPotential hPF hp hMoment hμ I w r a k ω :=
      (ae_phasePeriodDefect_eq_preserved hPF hp hMoment hμ I hdiv w r a hsub).mono (fun _ h => h k)
    have hraw := integrable_rawSignedPeriod hPF I (inputRoad I (Gauges.copyOrientation I r))
      (Gauges.retained I r.1.1) r.1.1 (Gauges.seedCopy I r z) z k
    have hnext := integrable_preservedCutPotential hPF hp hMoment hμ I w r a (k+1 : ℤ)
    have hprev := integrable_preservedCutPotential hPF hp hMoment hμ I w r a k
    have hdiff : Integrable (fun ω =>
        rawSignedPeriod I (inputRoad I (Gauges.copyOrientation I r)) (Gauges.retained I r.1.1)
          r.1.1 (Gauges.seedCopy I r z) z k ω -
          preservedCutPotential hPF hp hMoment hμ I w r a (k+1 : ℤ) ω) (I.Q F) := hraw.sub hnext
    refine ⟨((hraw.sub hnext).add hprev).congr (he.mono fun _ h => h.symm), ?_⟩
    rw [integral_congr_ae he, integral_add hdiff hprev,
      integral_sub hraw hnext,
      integral_preservedCutPotential_eq_zeroCut hPF hp hMoment hμ I w r a hsub (k+1),
      integral_preservedCutPotential_eq_zeroCut hPF hp hMoment hμ I w r a hsub k,
      sub_add_cancel]
    rw [integral_rawSignedPeriod hPF]
    exact integral_inputRoad_signedPeriod_le I (Gauges.copyOrientation I r)
  · rw [phasePeriodDefect_eq_world_of_not_preserved hPF hp hMoment hμ I w r a hsub]
    refine ⟨integrable_worldPeriodDefect hPF I _
      (Gauges.calibration_spec hPF hp hMoment hμ I.f) _ _ _ _ _, ?_⟩
    rw [integral_worldPeriodDefect hPF I _ (Gauges.calibration_spec hPF hp hMoment hμ I.f)]
    exact integral_inputRoad_signedPeriod_le I (Gauges.copyOrientation I r)

theorem ae_phasePeriodDefect_nonneg (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, ∀ k : ℤ, 0 ≤ phasePeriodDefect hPF hp hMoment hμ I w r a k ω := by
  have hm := Recipes.Integrator.measurePreserving_environment hPF I w
  filter_upwards [hm.quasiMeasurePreserving.ae
    (Gauges.calibration_spec hPF hp hMoment hμ I.f).ae_edge_domination] with ω hω
  intro k
  apply intervalDefect_nonneg (fun j => (le_abs_self _).trans (hω _ _ _))
  exact monotone_cutParameter _ (by linarith)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
