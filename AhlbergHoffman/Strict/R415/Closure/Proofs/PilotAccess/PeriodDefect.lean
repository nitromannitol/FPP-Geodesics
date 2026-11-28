/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Envelope
import Mathlib.Tactic

/-! # Period defects of the template roads

The moment bounds of the access period defects, for the template's own world. At a phase template
the road of
a label is its road at the template's fixed phase and the environment is the sample's, so the marked
period defect is `LocalComparison.phasePeriodDefect` of the world and copy at that phase
(`envelopePeriodDefect_withPhases`), which is integrable with mean at most `β`
(`LocalComparison.phasePeriodDefect_moments`). It is nonnegative on the calibration's edge domination
event.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope
  AhlbergHoffman.Strict.Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem envelopePeriodDefect_withPhases (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (k : ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    RealizedAccess.envelopePeriodDefect hPF hp hMoment hμ I o ℓ k (withPhases I π ω) =
      Integrator.LocalComparison.phasePeriodDefect hPF hp hMoment hμ I (RealizedAccess.world o)
        (RealizedAccess.copy I o ℓ) (fixedPhase I (RealizedAccess.copy I o ℓ) π) k ω := by
  have hr : RealizedAccess.road I o ℓ (withPhases I π ω) =
      Gauges.roadAtPhase I (RealizedAccess.world o) (RealizedAccess.copy I o ℓ)
        (fixedPhase I (RealizedAccess.copy I o ℓ) π) ω :=
    road_withPhases I (RealizedAccess.world o) (RealizedAccess.copy I o ℓ) π ω
  unfold RealizedAccess.envelopePeriodDefect Integrator.LocalComparison.phasePeriodDefect
  simp only
  rw [hr]
  change intervalDefect _ (World.environment _ _ (withPhases I π ω)) _ _ _ = _
  rw [environment_withPhases]
  push_cast
  rfl

/-- **The marked period defect at a phase template** is integrable, almost surely nonnegative, and
has mean at most `β`. -/
theorem period_defect_template_moments (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (ℓ : RoadLabel) (k : ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    Integrable (fun ω => RealizedAccess.envelopePeriodDefect hPF hp hMoment hμ I o ℓ k
        (withPhases I π ω)) (I.Q F) ∧
      (∀ᵐ ω ∂I.Q F, 0 ≤ RealizedAccess.envelopePeriodDefect hPF hp hMoment hμ I o ℓ k
        (withPhases I π ω)) ∧
      (∫ ω, RealizedAccess.envelopePeriodDefect hPF hp hMoment hμ I o ℓ k (withPhases I π ω) ∂I.Q F)
        ≤ I.β := by
  have he : (fun ω => RealizedAccess.envelopePeriodDefect hPF hp hMoment hμ I o ℓ k
      (withPhases I π ω)) = Integrator.LocalComparison.phasePeriodDefect hPF hp hMoment hμ I
        (RealizedAccess.world o) (RealizedAccess.copy I o ℓ)
        (fixedPhase I (RealizedAccess.copy I o ℓ) π) k :=
    funext (envelopePeriodDefect_withPhases hPF hp hMoment hμ I o ℓ k π)
  obtain ⟨hi, hm⟩ := Integrator.LocalComparison.phasePeriodDefect_moments hPF hp hMoment hμ I hdiv
    (RealizedAccess.world o) (RealizedAccess.copy I o ℓ)
    (fixedPhase I (RealizedAccess.copy I o ℓ) π) k
  refine ⟨by rw [he]; exact hi, ?_, by rw [he]; exact hm⟩
  have hmp := Recipes.Integrator.measurePreserving_environment hPF I (RealizedAccess.world o)
  filter_upwards [hmp.quasiMeasurePreserving.ae
    (ae_all_intervalDefect_nonneg (Gauges.calibration_spec hPF hp hMoment hμ I.f))] with ω hω
  rw [envelopePeriodDefect_withPhases]
  exact hω _ _ _ (monotone_cutParameter _ (by exact_mod_cast (show k ≤ k + 1 by omega)))

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
