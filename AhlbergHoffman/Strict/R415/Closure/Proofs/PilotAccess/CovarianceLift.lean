/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.EnvelopeCovariance
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessEnvelope
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCuts.CutEventProbability
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited.CoarseKernel
import Mathlib.Tactic

/-! # From phase templates to random phases

The covariance event `{ω | U_{c+v}(ω) = U_c(T ω)}` is measurable (the envelope is measurable, and
so is the completed coarse shift). Its preimage under every phase template has full
measure (covariance at a phase template), so it has full measure by the disintegration over the phase coordinates
(`ae_of_withPhases'`, restated from `PilotAudited.ae_of_withPhases` so as not to import `Defs.Fields`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- An event whose preimage under every phase template has full measure has full measure. -/
theorem ae_of_withPhases' (I : Run P p S) {E : Set I.Ω} (hE : MeasurableSet E)
    (h : ∀ π, ∀ᵐ ω ∂I.Q F, withPhases I π ω ∈ E) : ∀ᵐ ω ∂I.Q F, ω ∈ E := by
  rw [ae_iff]
  exact le_antisymm (PilotCuts.measure_le_of_withPhases I hE.compl
    fun π => (ae_iff.1 (h π)).le) bot_le

/-- **The access envelope is covariant under the completed coarse shift** once it
is so at every phase template. -/
theorem accessEnvelope_ccs_of_templates (D : AccessDesign) (I : Run P p S) (o : Fin 2) (d : Site)
    (c : ℤ × ℤ)
    (h : ∀ π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ),
      (fun ω => RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o
          (c + siteVec (RealizedAccess.relativeSite o d)) (withPhases I π ω)) =ᵐ[I.Q F]
        fun ω => RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c
          (completedCoarseShift I (RealizedAccess.world o) d (withPhases I π ω))) :
    (fun ω => RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o
        (c + siteVec (RealizedAccess.relativeSite o d)) ω) =ᵐ[I.Q F]
      fun ω => RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c
        (completedCoarseShift I (RealizedAccess.world o) d ω) := by
  have hm1 := measurable_accessEnvelope hPF hp hMoment hμ D I o
    (c + siteVec (RealizedAccess.relativeSite o d))
  have hm2 := (measurable_accessEnvelope hPF hp hMoment hμ D I o c).comp
    (PilotAudited.measurable_completedCoarseShift I (RealizedAccess.world o) d)
  exact ae_of_withPhases' I (measurableSet_eq_fun hm1 hm2) fun π => h π

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
