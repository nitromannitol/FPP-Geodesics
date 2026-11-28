/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Main
public import AhlbergHoffman.Strict.R415.Closure.Proposals.O011
public import AhlbergHoffman.Strict.R415.Closure.Proposals.O012

/-! Term-level checks that the statements using the run conditions apply as stated.
They check how the statements fit together and prove nothing new. -/
@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Round2Checks
open Integrator Recipes Recipes.Access RealizedAccess

example : Proposals.O011.access_envelope_mean_proposed := @access_envelope_mean

variable {P : Measure Config} [IsProbabilityMeasure P]
  {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : PlaneNorm}
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
  (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
  (hnumeric : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
  (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
  (hinit : initialBounds hPF hp hMoment hμ I)

include hPF hp hMoment hAtom hμ hnumeric hinit

omit hAtom in
/-- Only existing numeric conjuncts and admission bounds are consumed. -/
theorem numeric_run_conditions : 66 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
    (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) ∧ 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ) := by
  have hplan := hnumeric.2.2.1 I.f I.request
  refine ⟨?_,?_,(side_iff_formula I).mp
    (side_of_initialBounds hPF hp hMoment hμ hnumeric I hinit),
    fine_of_initialBounds hPF hp hMoment hμ hnumeric I hinit⟩
  · exact le_of_eq hplan.1.symm
  · exact le_of_eq hplan.2.1.symm

example (D : AccessDesign) : ∃ CU : ℝ, 0 < CU ∧ ∀ (o : Fin 2) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)),
    (∫⁻ ω, localU hPF hp hMoment hμ D I o c (withPhases I π ω) ∂I.Q F) ≤
      ENNReal.ofReal (CU*I.β) := by
  obtain ⟨hH,hC,hRun,hfine⟩ := numeric_run_conditions hPF hp hMoment hμ hnumeric I hinit
  obtain ⟨CU,hCU,hU⟩ := access_envelope_mean hPF hp hMoment hAtom hμ D I.plan.H I.plan.Cnet hH hC
  exact ⟨CU,hCU,fun o c π => hU _ I rfl rfl hRun hRun.2.2.2.1.2.2.1 hfine o c π⟩

example (D : AccessDesign)
    (hγ : max (P10.initializationExponent p) (chi p) < D.gaugeExponent)
    (hγ1 : D.gaugeExponent < 1) :
    ∃ CV : ℝ, 0 < CV ∧ ∃ N : ℕ, N ≤ (I.n : ℕ) → ∀ (o : Fin 2) (c : ℤ × ℤ)
      (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)),
      (∫⁻ ω, localV hPF hp hMoment hμ D I o c (withPhases I π ω) ∂I.Q F) ≤
        ENNReal.ofReal (CV*(I.n : ℝ)^D.gaugeExponent) := by
  obtain ⟨hH,hC,hRun,hfine⟩ := numeric_run_conditions hPF hp hMoment hμ hnumeric I hinit
  obtain ⟨CV,hCV,N,hV⟩ := gauge_envelope_sublinear_mean hPF hp hMoment hAtom hμ D
    I.plan.H I.plan.Cnet hH hC hγ hγ1
  exact ⟨CV,hCV,N I.f I.plan I.C,fun hN o c π =>
    hV _ I rfl rfl hRun hRun.2.2.2.1.2.2.1 hN hfine o c π⟩

example (D : AccessDesign)
    (hγ : max (P10.initializationExponent p) (chi p) < D.gaugeExponent)
    (hγ1 : D.gaugeExponent < 1) :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, N ≤ (I.n : ℕ) → ∀ (o : Fin 2) (c : ℤ × ℤ)
      (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)),
      Integrable (fun ω => (RealizedAccess.objective hPF hp hMoment hμ D I o c
        (withPhases I π ω) : ℝ)) (I.Q F) ∧
      (∫ ω, (RealizedAccess.objective hPF hp hMoment hμ D I o c (withPhases I π ω) : ℝ)
        ∂I.Q F) ≤ A := by
  obtain ⟨hH,hC,hRun,hfine⟩ := numeric_run_conditions hPF hp hMoment hμ hnumeric I hinit
  obtain ⟨A,hA,N,h17⟩ := cut_objective_mean hPF hp hMoment hAtom hμ D
    I.plan.H I.plan.Cnet hH hC hγ hγ1
  exact ⟨A,hA,N I.f I.plan I.C,fun hN o c π =>
    h17 _ I rfl rfl hRun hRun.2.2.2.1.2.2.1 hN hfine o c π⟩

example (o : Fin 2) (m : ℕ) (hm : 4 ≤ m) :
    let D := sourceDesign p I.plan.g o I.plan.H m
    let Sp := corridorSpacing D I.plan.H
    ∀ (v : Fin 2 → Fin (Sp : ℕ)) (tt : Fin D.τ)
      (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (e : CorridorTerm),
      Integrable (rawTerm hPF hp hMoment hμ D I o (D.type tt) Sp v π e) (I.Q F) ∧
      (term hPF hp hMoment hμ D I o (D.type tt) Sp v π e =ᵐ[I.Q F]
        rawTerm hPF hp hMoment hμ D I o (D.type tt) Sp v π e) ∧
      (∫ ω, rawTerm hPF hp hMoment hμ D I o (D.type tt) Sp v π e ω ∂I.Q F) ≤
        corridorMeanBudget hPF hp hMoment hμ I.plan.H I.plan.Cnet m I.f D := by
  obtain ⟨hH,hC,hRun,hfine⟩ := numeric_run_conditions hPF hp hMoment hμ hnumeric I hinit
  intro D Sp v tt π e
  exact ⟨integrable_corridor_terms hPF hp hMoment hAtom hμ I hH hC hRun
      hRun.2.2.2.1.2.2.1 hfine o m hm v tt π e,
    corridor_terms_unobserved hPF hp hMoment hAtom hμ I hH hC hRun
      hRun.2.2.2.1.2.2.1 hfine o m hm v tt π e,
    corridorMeanBudget_spec hPF hp hMoment hμ hAtom I hH hC hRun
      hRun.2.2.2.1.2.2.1 hfine o m hm v tt π e⟩

example (o : Fin 2) (m : ℕ) (hm : 4 ≤ m) :
    let D := sourceDesign p I.plan.g o I.plan.H m
    let Sp := corridorSpacing D I.plan.H
    ∀ (v : Fin 2 → Fin (Sp : ℕ))
      (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (L : ℝ), 1 ≤ L → ∀ x,
      (∫ ω, endpoint hPF hp hMoment hμ I o Sp v π L x ω ∂I.Q F) ≤
        endpointMeanBudget hPF hp hMoment hμ I.plan.H I.plan.Cnet I.f := by
  obtain ⟨hH,hC,hRun,hfine⟩ := numeric_run_conditions hPF hp hMoment hμ hnumeric I hinit
  intro D Sp v π L hL x
  exact endpointMeanBudget_spec hPF hp hMoment hμ hAtom I hH hC hRun
    hRun.2.2.2.1.2.2.1 hfine o m hm v π L hL x

end AhlbergHoffman.Strict.R415.Closure.Round2Checks
