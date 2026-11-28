/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O006
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O011
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O025
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.CorridorMeans

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `corridor_terms_mean` (restated). Every raw corridor term has mean at most
an existential constant, depending on the law, the face and the design, times `Sp + 1`: a
connector's expected normalized corrected cost is bounded by the local envelopes and gauge
increments of its unit periods and switches, whose constants are law-dependent
(`access_envelope_mean`, `gauge_increment_mean`). A law-free explicit constant is not
derivable. The witness budget is the chosen constant (`corridorMeanBudget`), maximized over the
finitely many slab designs before the frame. -/
theorem corridor_terms_mean_obligation
    (_hO006 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.gauge_increment_mean)
    (hO011 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_envelope_mean)
    (_hO025 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.integrable_corridor_terms) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet) (m : ℕ),
  ∃ (C : AhlbergHoffman.Strict.FlatFace μ → AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign → ℝ),
    (∀ (f : AhlbergHoffman.Strict.FlatFace μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign),
      (0 : ℝ) < C f D) ∧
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
      ∀ (o : Fin (2 : ℕ)), (4 : ℕ) ≤ m →
      have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
      have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
      ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (t : Fin D.τ)
        (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ))
        (e : AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm),
        ∫ (ω : I.Ω),
            AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e ω ∂I.Q F ≤
          C I.f D * ((↑(↑Sp : ℕ) : ℝ) + 1)) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ H Cnet hH hC m
  refine ⟨fun _ D => 10 * Classical.choose (hO011 hPF hp hMoment hAtom hμ D H Cnet hH hC),
    fun _ D => mul_pos (by norm_num)
      (Classical.choose_spec (hO011 hPF hp hMoment hAtom hμ D H Cnet hH hC)).1, ?_⟩
  intro S I hHI hCI hside hdiv hfine o _
  exact fun v t π e => Proofs.PilotCorridors3.corridor_mean_source hPF hp hMoment hμ I hdiv hfine o
    m v t π e
    (Classical.choose_spec (hO011 hPF hp hMoment hAtom hμ (sourceDesign p I.plan.g o I.plan.H m) H
      Cnet hH hC)).1
    ((Classical.choose_spec (hO011 hPF hp hMoment hAtom hμ (sourceDesign p I.plan.g o I.plan.H m) H
      Cnet hH hC)).2 S I hHI hCI hside hdiv hfine o)

/-- Discharge the previously listed source lemmas. -/
theorem corridor_terms_mean :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet) (m : ℕ),
  ∃ (C : AhlbergHoffman.Strict.FlatFace μ → AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign → ℝ),
    (∀ (f : AhlbergHoffman.Strict.FlatFace μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign),
      (0 : ℝ) < C f D) ∧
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
      ∀ (o : Fin (2 : ℕ)), (4 : ℕ) ≤ m →
      have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
      have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
      ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (t : Fin D.τ)
        (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ))
        (e : AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm),
        ∫ (ω : I.Ω),
            AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e ω ∂I.Q F ≤
          C I.f D * ((↑(↑Sp : ℕ) : ℝ) + 1)) :=
  corridor_terms_mean_obligation @AhlbergHoffman.Strict.R415.Closure.gauge_increment_mean @AhlbergHoffman.Strict.R415.Closure.access_envelope_mean @AhlbergHoffman.Strict.R415.Closure.integrable_corridor_terms

end AhlbergHoffman.Strict.R415.Closure
