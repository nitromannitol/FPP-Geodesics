/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.NegativeMean
import Mathlib.Tactic

/-! # The normalized negative phased slot link

The bound on the mean of the normalized negative registered link value, for the
phased link: the envelope of
the phased negative link is integrable (its marked errors are differences of integrable phased
gauges and potentials), the slot link `phasedX a 0` is the phased infimum of the first row of the
primary world of its orientation, and dividing by `β` turns the envelope budget into the
normalized one.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The phased negative-link envelope is integrable. -/
theorem integrable_phasedNegativeEnvelope (I : Run P p S) (w : WorldKey) :
    Integrable (Closure.phasedNegativeEnvelope hPF hp hMoment hμ I w) (I.Q F) := by
  have hE (z : ℤ × ℤ) : Integrable (fun ω => Closure.phasedMarkedError hPF hp hMoment hμ I w z ω)
      (I.Q F) :=
    ((integrable_phasedProjectedGauge hPF hp hMoment hμ I _).congr
      (phasedGauge_ae_projected hPF hp hMoment hμ I _).symm).sub
      (Recipes.Integrator.integrable_potential hPF hp hMoment hμ I _)
  exact ((Recipes.Integrator.LinkCoding.MomentEstimates.integrable_anchorErrorEnvelope I
    (fun z ω => Closure.phasedMarkedError hPF hp hMoment hμ I w z ω) hE).const_mul 2).add
    (((Recipes.Integrator.LinkCoding.MomentEstimates.integrable_wallDefectEnvelope hPF hp hMoment
      hμ I w 0 (-2) 1).add
      (Recipes.Integrator.LinkCoding.MomentEstimates.integrable_wallDefectEnvelope hPF hp hMoment
        hμ I w 1 (-2) 1)).const_mul 3)

/-- The slot link of a link type is the phased infimum of the first row of its primary world. -/
theorem phasedX_zero (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (ω : I.Ω) :
    Closure.Improvement.phasedX hPF hp hMoment hμ I a 0 ω =
      (Closure.Improvement.phasedInfimum hPF hp hMoment hμ I
        (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) 0
        ((I.plan.g.s : ℝ) / 2) ω).toReal := by
  have hrow : (((0 : ℤ) : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) = (I.plan.g.s : ℝ) / 2 := by
    push_cast
    ring
  rw [Closure.Improvement.phasedX, hrow]

/-- **The normalized negative slot-link mean from the envelope bounds.** -/
theorem negative_phasedX_mean_le_of_envelope (I : Run P p S) (a : Fin (I.plan.links : ℕ))
    {C : ℝ}
    (hint : Integrable (fun ω => max (-(Closure.Improvement.phasedX hPF hp hMoment hμ I a 0 ω /
      I.β)) 0) (I.Q F))
    (hae : ∀ᵐ ω ∂I.Q F, max (-(Closure.Improvement.phasedInfimum hPF hp hMoment hμ I
        (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) 0
        ((I.plan.g.s : ℝ) / 2) ω).toReal) 0 ≤
      Closure.phasedNegativeEnvelope hPF hp hMoment hμ I
        (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) ω)
    (hmean : (∫ ω, Closure.phasedNegativeEnvelope hPF hp hMoment hμ I
        (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) ω ∂I.Q F) ≤
      C * I.β) :
    (∫ ω, max (-(Closure.Improvement.phasedX hPF hp hMoment hμ I a 0 ω / I.β)) 0 ∂I.Q F) ≤ C := by
  have hβ := I.β_pos
  set w := Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0
  set Y : I.Ω → ℝ := fun ω => max (-(Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w 0
    ((I.plan.g.s : ℝ) / 2) ω).toReal) 0 with hY
  have heq : (fun ω => max (-(Closure.Improvement.phasedX hPF hp hMoment hμ I a 0 ω / I.β)) 0) =
      fun ω => Y ω / I.β := by
    funext ω
    rw [phasedX_zero hPF hp hMoment hμ I a ω, hY, ← max_div_div_right hβ.le, zero_div, neg_div]
  have hYi : Integrable Y (I.Q F) := by
    rw [heq] at hint
    refine (hint.mul_const I.β).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    field_simp
  rw [heq, integral_div]
  exact (div_le_iff₀ hβ).mpr ((integral_mono_ae hYi
    (integrable_phasedNegativeEnvelope hPF hp hMoment hμ I w) hae).trans hmean)

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts
