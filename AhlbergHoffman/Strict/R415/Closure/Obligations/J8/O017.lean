/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O011
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O012
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J8.O016
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O007
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O008
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.ObjectiveMean

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `cut_objective_mean` (mean of the cut objective). -/
theorem cut_objective_mean_obligation
    (hO011 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_envelope_mean)
    (hO012 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.gauge_envelope_sublinear_mean)
    (hO016 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_cut_objective)
    (hO007 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_access_envelope)
    (_hO008 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_gauge_envelope) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign) (H : ℕ) (Cnet : ℝ)
  (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet)
  (_hγ :
    Max.max (AhlbergHoffman.Strict.R415.P10.initializationExponent p) (AhlbergHoffman.Strict.chi p) < D.gaugeExponent)
  (_hγ1 : D.gaugeExponent < (1 : ℝ)),
  ∃ (A : ℝ),
    (0 : ℝ) < A ∧
      ∃ (N : (f : AhlbergHoffman.Strict.FlatFace μ) → AhlbergHoffman.Strict.R415.Integrator.Plan f → ℝ → ℕ),
        ∀ (S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S),
          I.plan.H = H →
            I.plan.Cnet = Cnet →
            (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
              AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
                N I.f I.plan I.C ≤ (↑I.n : ℕ) →
                  (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
                      (↑(↑I.n : ℕ) : ℝ) →
                    ∀ (o : Fin (2 : ℕ)) (c : ℤ × ℤ)
                      (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
                      MeasureTheory.Integrable
                          (fun (ω : I.Ω) =>
                            (↑(AhlbergHoffman.Strict.R415.Closure.RealizedAccess.objective hPF hp hMoment hμ D I o c
                                  (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) :
                              ℝ))
                          (I.Q F) ∧
                        ∫ (ω : I.Ω),
                            (↑(AhlbergHoffman.Strict.R415.Closure.RealizedAccess.objective hPF hp hMoment hμ D I o c
                                  (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) :
                              ℝ) ∂I.Q F ≤
                          A) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ D H Cnet hH hC hγ hγ1
  obtain ⟨C, hC0, hU⟩ := hO011 hPF hp hMoment hAtom hμ D H Cnet hH hC
  obtain ⟨C', hC'0, N, hV⟩ := hO012 hPF hp hMoment hAtom hμ D H Cnet hH hC hγ hγ1
  refine ⟨2 ^ (Recipes.Access.cellBox (0, 0) D.supportRadius).card * C + C',
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hC0.le) hC'0, N, ?_⟩
  intro S I hIH hIC hrun hpd hN hfine o c π
  exact Proofs.PilotAccess.objective_mean_of hPF hp hMoment hμ D I o c π hC0.le hC'0.le
    (hO016 hPF hp hMoment hAtom hμ D I o c) (hO007 hPF hp hMoment hAtom hμ D I o c)
    (hU S I hIH hIC hrun hpd hfine o c π) (hV S I hIH hIC hrun hpd hN hfine o c π)

/-- Discharge the previously listed source lemmas. -/
theorem cut_objective_mean :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign) (H : ℕ) (Cnet : ℝ)
  (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet)
  (_hγ :
    Max.max (AhlbergHoffman.Strict.R415.P10.initializationExponent p) (AhlbergHoffman.Strict.chi p) < D.gaugeExponent)
  (_hγ1 : D.gaugeExponent < (1 : ℝ)),
  ∃ (A : ℝ),
    (0 : ℝ) < A ∧
      ∃ (N : (f : AhlbergHoffman.Strict.FlatFace μ) → AhlbergHoffman.Strict.R415.Integrator.Plan f → ℝ → ℕ),
        ∀ (S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S),
          I.plan.H = H →
            I.plan.Cnet = Cnet →
            (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
              AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
                N I.f I.plan I.C ≤ (↑I.n : ℕ) →
                  (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
                      (↑(↑I.n : ℕ) : ℝ) →
                    ∀ (o : Fin (2 : ℕ)) (c : ℤ × ℤ)
                      (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
                      MeasureTheory.Integrable
                          (fun (ω : I.Ω) =>
                            (↑(AhlbergHoffman.Strict.R415.Closure.RealizedAccess.objective hPF hp hMoment hμ D I o c
                                  (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) :
                              ℝ))
                          (I.Q F) ∧
                        ∫ (ω : I.Ω),
                            (↑(AhlbergHoffman.Strict.R415.Closure.RealizedAccess.objective hPF hp hMoment hμ D I o c
                                  (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) :
                              ℝ) ∂I.Q F ≤
                          A) :=
  cut_objective_mean_obligation @AhlbergHoffman.Strict.R415.Closure.access_envelope_mean @AhlbergHoffman.Strict.R415.Closure.gauge_envelope_sublinear_mean @AhlbergHoffman.Strict.R415.Closure.measurable_cut_objective @AhlbergHoffman.Strict.R415.Closure.measurable_access_envelope @AhlbergHoffman.Strict.R415.Closure.measurable_gauge_envelope

end AhlbergHoffman.Strict.R415.Closure
