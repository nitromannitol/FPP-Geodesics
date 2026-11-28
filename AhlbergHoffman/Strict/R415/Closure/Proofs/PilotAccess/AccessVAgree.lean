/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessUAgree
import Mathlib.Tactic

/-! # The gauge envelope agrees with its local kernel

The gauge envelope's suprema (centered gauges on a window, raw signed costs on pairs of window
parameters) are transported along each near label exactly as the access envelope's
(`gaugeEnvelope_congr`, from `near_transport`; the centering is deterministic), so at almost every
sample of a phase template the envelope is constant along the merges of its kernel
(`localV_ae_eq`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The gauge envelope reads only the declared neighbourhood** of its cell, at a sample whose
near roads track their nominal lines. -/
theorem gaugeEnvelope_congr (D : AccessDesign) (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : Fine I) (o : Fin 2)
    (c : ℤ × ℤ) {R : ℕ} {x x' : I.Ω}
    (hagree : ∀ q ∈ RealizedAccess.neighborhood I o R c, x q = x' q)
    (htr : ∀ ℓ ∈ nearLabels D.labelRadius c, ∀ u,
      ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (RealizedAccess.road I o ℓ x) u -
        toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) -
          (RealizedAccess.road I o ℓ x).1.2 u •
            Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ))‖ ≤
        (I.plan.g.s : ℝ) / 1000)
    (hLR : D.labelRadius ≤ R)
    (hR : 4 * (phasedRadius I : ℝ) + ((D.window : ℝ) + 2) + D.labelRadius + 5 ≤ R) :
    RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c x' =
      RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c x := by
  unfold RealizedAccess.gaugeEnvelope
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    obtain ⟨d, hwin, hgw, -⟩ := near_transport hPF hp hMoment hμ I hdiv hfine o (W := D.window)
      c hℓ hagree (htr ℓ hℓ) hLR hR
    refine iSup_shift₁ (d : ℝ) (fun u => hwin u) (fun u hu => ?_)
    rw [(hgw u hu).1]
  · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    obtain ⟨d, hwin, -, hraw⟩ := near_transport hPF hp hMoment hμ I hdiv hfine o (W := D.window)
      c hℓ hagree (htr ℓ hℓ) hLR hR
    refine iSup_shift₂ (d : ℝ) (d : ℝ) (fun u t => ?_) (fun u t h => ?_)
    · rw [hwin, hwin]
    · rw [hraw u t h.1 h.2]

/-- **The gauge envelope equals its local product kernel** at almost every sample of a
phase template. -/
theorem localV_ae_eq (D : AccessDesign) (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : Fine I) (o : Fin 2)
    (c : ℤ × ℤ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    (fun ω => RealizedAccess.localV hPF hp hMoment hμ D I o c (withPhases I π ω)) =ᵐ[I.Q F]
      fun ω => RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c (withPhases I π ω) := by
  filter_upwards [ae_tracking_withPhases hPF I o D.labelRadius c π] with ω hω
  have hconst : ∀ y, RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c
      (merge (RealizedAccess.neighborhood I o (RealizedAccess.envelopeRadius D I.plan.H) c)
        (withPhases I π ω) y) =
      RealizedAccess.gaugeEnvelope hPF hp hMoment hμ D I o c (withPhases I π ω) := fun y =>
    gaugeEnvelope_congr hPF hp hMoment hμ D I hdiv hfine o c
      (fun q hq => (ite_eq_left hq).symm) hω (labelRadius_le_envelopeRadius D I)
      (envelopeRadius_bound D I)
  simp only [RealizedAccess.localV, spatialKernel, hconst, lintegral_const, measure_univ, mul_one]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
