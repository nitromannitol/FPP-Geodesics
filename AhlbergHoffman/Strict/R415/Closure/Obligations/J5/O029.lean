/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O028
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O011
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical.EndpointMean

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `corridor_endpoint_signed_mean` (restated). The signed corridor endpoint
mean is at most an existential constant depending on the law and the face: it is bounded by the
access envelope and the period defects, whose constants are law-dependent. A law-free explicit
constant is not derivable. The witness budget is the chosen constant
(`endpointMeanBudget`). -/
theorem corridor_endpoint_signed_mean_obligation
    (hO028 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.integrable_corridor_endpoint)
    (hO011 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_envelope_mean) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet),
  ∃ (C : AhlbergHoffman.Strict.FlatFace μ → ℝ), (∀ (f : AhlbergHoffman.Strict.FlatFace μ), (0 : ℝ) < C f) ∧
    ∀ (S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S),
      I.plan.H = H → I.plan.Cnet = Cnet →
      (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
      AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
      (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ) →
      ∀ (o : Fin (2 : ℕ)) (m : ℕ), (4 : ℕ) ≤ m →
      have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
      have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
      ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ))
        (L : ℝ), (1 : ℝ) ≤ L →
        ∀ (x : AhlbergHoffman.Strict.R415.P4.Plane),
          ∫ (ω : I.Ω),
              AhlbergHoffman.Strict.R415.Closure.RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω ∂I.Q F ≤
            C I.f) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ H Cnet hH hC
  obtain ⟨C₀, hC₀, hU⟩ := hO011 hPF hp hMoment hAtom hμ Proofs.PilotPhysical.endpointDesign H Cnet
    hH hC
  refine ⟨fun _ => 2 * C₀, fun _ => mul_pos two_pos hC₀,
    fun S I hIH hIC hRun hdiv hfine o m hm => ?_⟩
  exact fun v π L hL x => Proofs.PilotPhysical.endpoint_mean_le hPF hp hMoment hμ I hdiv hfine o _ v
    π L x (hO028 hPF hp hMoment hAtom hμ I (by rw [hIH]; exact hH) (by rw [hIC]; exact hC) hdiv
      hfine o m hm v π L hL x) hC₀.le (fun c π' => hU S I hIH hIC hRun hdiv hfine o c π')

/-- Discharge the previously listed source lemmas. -/
theorem corridor_endpoint_signed_mean :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet),
  ∃ (C : AhlbergHoffman.Strict.FlatFace μ → ℝ), (∀ (f : AhlbergHoffman.Strict.FlatFace μ), (0 : ℝ) < C f) ∧
    ∀ (S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S),
      I.plan.H = H → I.plan.Cnet = Cnet →
      (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
      AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
      (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ) →
      ∀ (o : Fin (2 : ℕ)) (m : ℕ), (4 : ℕ) ≤ m →
      have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
      have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
      ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ))
        (L : ℝ), (1 : ℝ) ≤ L →
        ∀ (x : AhlbergHoffman.Strict.R415.P4.Plane),
          ∫ (ω : I.Ω),
              AhlbergHoffman.Strict.R415.Closure.RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω ∂I.Q F ≤
            C I.f) :=
  corridor_endpoint_signed_mean_obligation @AhlbergHoffman.Strict.R415.Closure.integrable_corridor_endpoint @AhlbergHoffman.Strict.R415.Closure.access_envelope_mean

end AhlbergHoffman.Strict.R415.Closure
