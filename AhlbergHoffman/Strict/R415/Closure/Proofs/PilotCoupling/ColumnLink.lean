/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling.WorldShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.InfimumShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.GaugeShift
import Mathlib.Tactic

/-! # The column law of the primary link

The slot shift by `j` periods along `o` fixes the primary world's key. It moves column `0` at row
`r − j s` of the primary world to column `j` at row `r`, almost surely (`ae_phasedGauge_slotShift_eq`, `phasedInfimum_slotShift_eq` in
`PilotReplacement`). The slot shift is a law-preserving
measurable equivalence, so the two links have the same law (`column_link_law`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The primary link at column `j` and row `r` has the law of column `0` at row `r − j s`.** -/
theorem column_link_law (I : Run P p S) (o : Fin 2) (j : ℤ) (row : ℝ) :
    (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey WorldKind.primary o 0) j row ω).toReal / I.β) =
    (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey WorldKind.primary o 0) 0 (row - (j : ℝ) * (I.plan.g.s : ℝ)) ω).toReal /
        I.β) := by
  have hfix : Recipes.Output.transitionKeyShift.act (j • I.periods o)
      (Gauges.worldKey WorldKind.primary o 0) = Gauges.worldKey WorldKind.primary o 0 :=
    PilotReplacement.keyShift_fixed _ (by decide) o 0 _
  have hae : (fun ω => (phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey WorldKind.primary o 0) j row ω).toReal / I.β) =ᵐ[I.Q F]
      fun ω => (phasedInfimum hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0) 0
        (row - (j : ℝ) * (I.plan.g.s : ℝ)) (Recipes.Output.slotShift I o j ω)).toReal / I.β := by
    have hG : ∀ᵐ ω ∂I.Q F, ∀ (w : WorldKey) (J K : ℤ), Gauges.orientation w = o →
        phasedMarkedGauge hPF hp hMoment hμ I w J (Recipes.Output.slotShift I o j ω) K =
          phasedMarkedGauge hPF hp hMoment hμ I
            (Recipes.Output.transitionKeyShift.act (j • I.periods o) w) (J+j) ω K := by
      refine ae_all_iff.mpr fun w => ae_all_iff.mpr fun J => ae_all_iff.mpr fun K => ?_
      by_cases hw : Gauges.orientation w = o
      · filter_upwards [PilotReplacement.ae_markedGauge_slotShift hPF hp hMoment hμ I o j w hw J K]
          with ω h _
        exact h
      · exact Filter.Eventually.of_forall fun ω h => absurd h hw
    filter_upwards [hG] with ω hω
    have h := PilotReplacement.phasedInfimum_slotShift_eq hPF hp hMoment hμ I o j ω (fun w hw J K => hω w J K hw)
      (Gauges.worldKey WorldKind.primary o 0) (Gauges.orientation_worldKey _ _ _) 0
      (row - (j : ℝ) * (I.plan.g.s : ℝ))
    rw [hfix, zero_add, sub_self, sub_zero,
      show row - (j : ℝ) * (I.plan.g.s : ℝ) + (j : ℝ) * (I.plan.g.s : ℝ) = row by ring] at h
    rw [h]
  rw [Measure.map_congr hae]
  exact map_comp_equiv (PilotReplacement.slotShiftEquiv I o j)
    (Recipes.Output.measurePreserving_slotShift hPF I o j)
    (fun ω => (phasedInfimum hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0) 0
      (row - (j : ℝ) * (I.plan.g.s : ℝ)) ω).toReal / I.β)

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling
