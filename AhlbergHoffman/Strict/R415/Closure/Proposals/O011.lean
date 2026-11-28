/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side

/-! # The access envelope mean bound with the run condition

`access_envelope_mean_proposed` bounds the mean of the local access envelope `localU` by `C β`, for every run with
`I.plan.H = H`, `I.plan.Cnet = Cnet`, `hdiv` and `hfine` that also satisfies the run condition of
`gauge_increment_mean`: `2 ≤ links`, `g.s = request.s`, `Primary.phaseDivisor ∣ n`, the local-comparison side
(`64 ≤ H`, `100 ≤ Cnet`, `hdiv`, `scaleThreshold ≤ n`), `‖frame‖/n ≤ s/1000` and `s·m ∈ 128ℤ`.

The run condition is needed: `gauge_increment_mean` controls the gauge increments only under it. `hdiv` gives the
Primary divisor (same formula). `hfine` should give `scaleThreshold ≤ n`, since `networkFrame` is `frame` composed
with an inverse shear. `2 ≤ links`, `g.s = request.s`, `‖frame‖/n ≤ s/1000` and `s·m ∈ 128ℤ` do not follow:
`Schedule` is arbitrary. For runs without them no hypothesis controls the gauges, so the bound `E U_c ≤ Cβ` does
not follow.

This is the statement of `access_envelope_mean`. Its proof dominates the corrected costs in a window by the period
defects plus gauge-minus-potential increments (`gauge_increment_mean` for consecutive marked labels and for crossing
labels at a common point), and bounds the template moments of the period defects and of the marked errors.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Proposals.O011
open Integrator Recipes Recipes.Access

/-- The mean bound for the access envelope, with the run condition of `gauge_increment_mean`. -/
def access_envelope_mean_proposed : Prop :=
  ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign) (H : ℕ) (Cnet : ℝ)
  (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet),
  ∃ (C : ℝ),
    (0 : ℝ) < C ∧
      ∀ (S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S),
        I.plan.H = H →
          I.plan.Cnet = Cnet →
          (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧ PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
            AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
              (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
                  (↑(↑I.n : ℕ) : ℝ) →
                ∀ (o : Fin (2 : ℕ)) (c : ℤ × ℤ)
                  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
                  ∫⁻ (ω : I.Ω),
                      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.localU hPF hp hMoment hμ D I o c
                        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) ∂I.Q F ≤
                    ENNReal.ofReal (C * I.β)

end AhlbergHoffman.Strict.R415.Closure.Proposals.O011
