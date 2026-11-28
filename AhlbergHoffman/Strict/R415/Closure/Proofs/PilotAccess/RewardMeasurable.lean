/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.LocalizedAccess
import Mathlib.Tactic

/-! # Measurability of the local tunnel reward

The local envelope `localU` and the charge are product kernels of the (measurable) access envelopes;
the improvement is a measurable function of the (measurable) tunnel infimum; the raw reward is the
positive part of their difference and the local reward a product kernel of it. The measurability of
the envelopes and of the infimum enters as hypotheses.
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

theorem measurable_localU (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (hU : Measurable (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c)) :
    Measurable (RealizedAccess.localU hPF hp hMoment hμ D I o c) :=
  measurable_spatialKernel _ _ hU

theorem measurable_charge (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site)
    (hU : ∀ c, Measurable (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c)) :
    Measurable (RealizedAccess.charge hPF hp hMoment hμ D I o ty z) := by
  unfold RealizedAccess.charge
  refine Measurable.div_const (Measurable.add ?_ ?_) _
  · exact ((measurable_spatialKernel _ _
      (measurable_localU hPF hp hMoment hμ D I o _ (hU _))).ennreal_toNNReal).coe_nnreal_real
  · exact ((measurable_spatialKernel _ _
      (measurable_localU hPF hp hMoment hμ D I o _ (hU _))).ennreal_toNNReal).coe_nnreal_real

theorem measurable_improvement (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site)
    (hT : Measurable (RealizedAccess.infimum hPF hp hMoment hμ I o ty z)) :
    Measurable (RealizedAccess.improvement hPF hp hMoment hμ I o ty z) := by
  unfold RealizedAccess.improvement
  exact hT.ereal_toReal.neg.div_const _

theorem measurable_rawReward (D : AccessDesign) (I : Run P p S) (o : Fin 2) (z : Site)
    (t : Fin D.τ) (hU : ∀ c, Measurable (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c))
    (hT : ∀ ty z, Measurable (RealizedAccess.infimum hPF hp hMoment hμ I o ty z)) :
    Measurable (RealizedAccess.rawReward hPF hp hMoment hμ D I o z t) := by
  unfold RealizedAccess.rawReward tunnelReward
  exact ((measurable_improvement hPF hp hMoment hμ I o _ z (hT _ z)).sub
    (measurable_charge hPF hp hMoment hμ D I o _ z hU)).real_toNNReal

/-- **The local tunnel reward is measurable.** -/
theorem measurable_reward (D : AccessDesign) (I : Run P p S) (o : Fin 2) (z : Site) (t : Fin D.τ)
    (hU : ∀ c, Measurable (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c))
    (hT : ∀ ty z, Measurable (RealizedAccess.infimum hPF hp hMoment hμ I o ty z)) :
    Measurable (RealizedAccess.reward hPF hp hMoment hμ D I o z t) := by
  unfold RealizedAccess.reward
  exact (measurable_spatialKernel _ _
    (measurable_rawReward hPF hp hMoment hμ D I o z t hU hT).coe_nnreal_ennreal).ennreal_toNNReal

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
