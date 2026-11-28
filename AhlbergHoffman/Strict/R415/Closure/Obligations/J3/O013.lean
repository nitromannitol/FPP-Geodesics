/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.TunnelCoding

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Measurability of the tunnel infimum. -/
theorem measurable_tunnel_infimum :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (o : Fin (2 : ℕ))
  (ty : AhlbergHoffman.Strict.R415.Recipes.Access.TestType) (z : AhlbergHoffman.Strict.R415.Recipes.Access.Site),
  Measurable (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.infimum hPF hp hMoment hμ I o ty z) := by
  intro P _ F _ p μ S hPF hp hMoment _ hμ I o ty z
  exact Proofs.PilotAccess.measurable_infimum hPF hp hMoment hμ I o ty z

end AhlbergHoffman.Strict.R415.Closure
