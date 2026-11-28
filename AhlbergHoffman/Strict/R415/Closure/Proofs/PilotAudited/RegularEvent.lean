/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Fields
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCuts.CutEventProbability
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RewardMeasurable
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessEnvelope
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.TunnelCoding
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited.RoadCovariance
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Integrability
public import AhlbergHoffman.Infra.Shape.Cylinder
import Mathlib.Tactic

/-! # The regular event has probability one

The raw regular event is a countable intersection; each clause holds almost surely.

* **Tracking.** Each realized access road is a world road at its copy, which tracks its
  displacement along the copy's direction (`ae_road_tracking`); the copy direction is the output
  direction of the label's orientation.
* **Calibration.** Each template environment has law `P` (`measurePreserving_environment`), and the
  chosen calibration is additive and bounded by passage times `P`-almost surely; passage times are
  at most walk costs.
* **Local representatives.** The local fields agree with their physical formulas at every fixed
  phase assignment (the access and gauge envelopes and the tunnel reward). Under the product law, fixing the phases of a sample to those
  of an independent sample is again a sample, so a measurable event holding at every fixed phase
  assignment holds almost surely (`measure_le_of_withPhases`). The fields are measurable (the
  envelopes, the tunnel infimum and the reward).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem countable_roadLabel : Countable RoadLabel :=
  Function.Injective.countable (f := fun l : RoadLabel => (l.family, l.index))
    fun ⟨a, b⟩ ⟨c, d⟩ h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

theorem countable_site : Countable Site :=
  Function.Injective.countable siteBasis.equivFun.injective

/-- A measurable event holding at every fixed phase assignment holds almost surely. -/
theorem ae_of_withPhases {S : Schedule μ} (I : Run P p S) {E : Set I.Ω} (hE : MeasurableSet E)
    (h : ∀ π, ∀ᵐ ω ∂I.Q F, withPhases I π ω ∈ E) : ∀ᵐ ω ∂I.Q F, ω ∈ E := by
  rw [ae_iff]
  exact le_antisymm (Proofs.PilotCuts.measure_le_of_withPhases I hE.compl
    fun π => (ae_iff.1 (h π)).le) bot_le

/-- The direction of a realized access copy is the output direction of the label's orientation. -/
theorem copyDirection_copy {S : Schedule μ} (I : Run P p S) (o : Fin 2) (l : RoadLabel) :
    Recipes.Integrator.copyDirection I (RealizedAccess.copy I o l) =
      Recipes.Output.outputDirection I.plan.g
        (if l.family = 0 then o else Gauges.transverse o) := by
  unfold Recipes.Integrator.copyDirection
  rw [copyOrientation_copy I o l]
  rcases l with ⟨fam, idx⟩
  have hfam : fam = 0 ∨ fam = 1 := by fin_cases fam <;> simp
  rcases hfam with rfl | rfl <;> fin_cases o <;>
    simp [Recipes.Output.outputDirection, Gauges.transverse] <;> rfl

/-- **Tracking clause.** -/
theorem ae_access_tracking (hPF : IsIIDWeights P F) {S : Schedule μ} (I : Run P p S) :
    ∀ᵐ ω ∂I.Q F, ∀ (o : Fin 2) (l : RoadLabel) (u : ℝ),
      ‖I.plan.g.frame ((1/(I.n : ℝ)) •
        (walkPoint (RealizedAccess.road I o l ω) u-
          toPlane (Gauges.displacement I (RealizedAccess.copy I o l) ω)) -
        (RealizedAccess.road I o l ω).1.2 u • Recipes.Output.outputDirection I.plan.g
          (if l.family = 0 then o else Gauges.transverse o))‖ ≤ (I.plan.g.s : ℝ)/1000 := by
  have := countable_roadLabel
  refine ae_all_iff.2 fun o => ae_all_iff.2 fun l => ?_
  filter_upwards [Recipes.Integrator.ae_road_tracking hPF I (RealizedAccess.world o)
    (RealizedAccess.copy I o l)] with ω hω u
  rw [← copyDirection_copy I o l]
  exact hω u

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Calibration clauses** in one template environment. -/
theorem ae_calibration_clauses {S : Schedule μ} (I : Run P p S) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F,
      (∀ (x y z : ℤ × ℤ),
        Gauges.calibration hPF hp hMoment hμ I.f (RealizedAccess.environment I o ω) x z =
          Gauges.calibration hPF hp hMoment hμ I.f (RealizedAccess.environment I o ω) x y +
          Gauges.calibration hPF hp hMoment hμ I.f (RealizedAccess.environment I o ω) y z) ∧
      ∀ (x y : ℤ × ℤ) (γ : grid.Walk x y),
        Gauges.calibration hPF hp hMoment hμ I.f (RealizedAccess.environment I o ω) x y ≤
          (walkCost (RealizedAccess.environment I o ω) γ : ℝ) := by
  filter_upwards [(Recipes.Integrator.measurePreserving_environment hPF I
    (RealizedAccess.world o)).quasiMeasurePreserving.ae
    (Gauges.calibration_spec hPF hp hMoment hμ I.f).identities] with ω hω
  refine ⟨hω.1, fun x y γ => ?_⟩
  exact (le_abs_self _).trans ((hω.2.1 x y).trans
    (NNReal.coe_le_coe.2 (AhlbergHoffman.Shape.passageTime_le_walkCost _ γ)))

/-- **The regular event has probability one**, from the fixed-phase agreements. -/
theorem regular_prob_of {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hU : ∀ o c π, (fun ω => RealizedAccess.localU hPF hp hMoment hμ
        (designAt hPF hp hMoment hμ I o) I o c (withPhases I π ω)) =ᵐ[I.Q F]
      fun ω => RealizedAccess.accessEnvelope hPF hp hMoment hμ
        (designAt hPF hp hMoment hμ I o) I o c (withPhases I π ω))
    (hV : ∀ o c π, (fun ω => RealizedAccess.localV hPF hp hMoment hμ
        (designAt hPF hp hMoment hμ I o) I o c (withPhases I π ω)) =ᵐ[I.Q F]
      fun ω => RealizedAccess.gaugeEnvelope hPF hp hMoment hμ
        (designAt hPF hp hMoment hμ I o) I o c (withPhases I π ω))
    (hR : ∀ o z (s : Fin (designAt hPF hp hMoment hμ I o).τ) π,
      (fun ω => RealizedAccess.reward hPF hp hMoment hμ
        (designAt hPF hp hMoment hμ I o) I o z s (withPhases I π ω)) =ᵐ[I.Q F]
      fun ω => RealizedAccess.rawReward hPF hp hMoment hμ
        (designAt hPF hp hMoment hμ I o) I o z s (withPhases I π ω)) :
    I.Q F (regular hPF hp hMoment hμ I) = 1 := by
  have := countable_site
  have hAm : ∀ o c, Measurable (RealizedAccess.accessEnvelope hPF hp hMoment hμ
      (designAt hPF hp hMoment hμ I o) I o c) := fun o c =>
    Proofs.PilotAccess.measurable_accessEnvelope hPF hp hMoment hμ _ I o c
  have hGm : ∀ o c, Measurable (RealizedAccess.gaugeEnvelope hPF hp hMoment hμ
      (designAt hPF hp hMoment hμ I o) I o c) := fun o c =>
    Proofs.PilotAccess.measurable_gaugeEnvelope hPF hp hMoment hμ _ I o c
  have hTm : ∀ o ty z, Measurable (RealizedAccess.infimum hPF hp hMoment hμ I o ty z) :=
    fun o ty z => Proofs.PilotAccess.measurable_infimum hPF hp hMoment hμ I o ty z
  have h1 := ae_access_tracking hPF I
  have h23 : ∀ᵐ ω ∂I.Q F, ∀ o : Fin 2, _ :=
    ae_all_iff.2 fun o => ae_calibration_clauses hPF hp hMoment hμ I o
  have h4 : ∀ᵐ ω ∂I.Q F, ∀ (o : Fin 2) (c : ℤ × ℤ),
      RealizedAccess.localU hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o c ω =
        RealizedAccess.accessEnvelope hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o c ω :=
    ae_all_iff.2 fun o => ae_all_iff.2 fun c => ae_of_withPhases I
      (measurableSet_eq_fun (measurable_spatialKernel _ _ (hAm o c)) (hAm o c)) (hU o c)
  have h5 : ∀ᵐ ω ∂I.Q F, ∀ (o : Fin 2) (c : ℤ × ℤ),
      RealizedAccess.localV hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o c ω =
        RealizedAccess.gaugeEnvelope hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o c ω :=
    ae_all_iff.2 fun o => ae_all_iff.2 fun c => ae_of_withPhases I
      (measurableSet_eq_fun (measurable_spatialKernel _ _ (hGm o c)) (hGm o c)) (hV o c)
  have h6 : ∀ᵐ ω ∂I.Q F, ∀ (o : Fin 2) (z : Site) (s : Fin (designAt hPF hp hMoment hμ I o).τ),
      RealizedAccess.reward hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o z s ω =
        RealizedAccess.rawReward hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o z s ω :=
    ae_all_iff.2 fun o => ae_all_iff.2 fun z => ae_all_iff.2 fun s => ae_of_withPhases I
      (measurableSet_eq_fun
        (Proofs.PilotAccess.measurable_reward hPF hp hMoment hμ _ I o z s (hAm o) (hTm o))
        (Proofs.PilotAccess.measurable_rawReward hPF hp hMoment hμ _ I o z s (hAm o) (hTm o)))
      (hR o z s)
  have hraw : ∀ᵐ ω ∂I.Q F, ω ∈ regularRaw hPF hp hMoment hμ I := by
    filter_upwards [h1, h23, h4, h5, h6] with ω h1 h23 h4 h5 h6
    exact ⟨h1, fun o x y z => (h23 o).1 x y z, fun o x y γ => (h23 o).2 x y γ, h4, h5, h6⟩
  rw [regular, prob_compl_eq_one_iff (measurableSet_toMeasurable _ _), measure_toMeasurable]
  exact ae_iff.1 hraw

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited
