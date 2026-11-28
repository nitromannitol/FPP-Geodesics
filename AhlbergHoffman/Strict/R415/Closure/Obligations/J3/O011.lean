/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O006
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O011Parts
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O009
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `access_envelope_mean` (the mean of the access envelope), assembled from the window
domination, the template moments of the period defects and of the marked errors, and
`local_U_agrees`. -/
theorem access_envelope_mean_obligation
    (hDom : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_window_domination)
    (hDefect : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_period_defect_template_moments)
    (hError : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_marked_errors_template_moments)
    (hO009 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.local_U_agrees) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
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
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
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
                    ENNReal.ofReal (C * I.β)) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ D H Cnet hH hC
  let Cg := RealizedAccess.envelopeIncrementConstant D H Cnet
  let CU := RealizedAccess.envelopeMeanConstant D H Cnet
  refine ⟨max 1 CU, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro S I hHI hCI hRun hdiv hfine o c π
  rw [lintegral_congr_ae (hO009 hPF hp hMoment hAtom hμ D I (hHI ▸ hH) (hCI ▸ hC)
    hdiv hfine o c π)]
  let J := Recipes.Access.nearLabels D.labelRadius c
  let W := RealizedAccess.envelopeWindowBound hPF hp hMoment hμ D I o c π
  let K : ℝ := 5*((Recipes.Integrator.Envelope.windowSpan D.window : ℝ)+1)+
    6*((Recipes.Integrator.Envelope.windowSpan D.window : ℝ)+2)*Cg
  let N : ℕ := 2*(2*D.labelRadius+1)
  let a : ℕ := D.mult*(1+2*J.card)
  let b : I.Ω → ℝ := fun ω => ∑ ℓ ∈ J, W ℓ ω
  have hCg : 0 ≤ Cg := by
    dsimp [Cg,RealizedAccess.envelopeIncrementConstant]
    positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hW (ℓ : Recipes.Access.RoadLabel) (hℓ : ℓ ∈ J) :
      Integrable (W ℓ) (I.Q F) ∧ (∫ ω, W ℓ ω ∂I.Q F) ≤ K*I.β := by
    have h := access_window_bound_moments hPF hp hMoment hμ hDefect hError
      D I hRun hdiv o c π ℓ hℓ
    simpa only [hHI,hCI] using h
  have hpos : ∀ᵐ ω ∂I.Q F, ∀ ℓ ∈ J, 0 ≤ W ℓ ω := by
    have hp : ∀ᵐ ω ∂I.Q F, ∀ ℓ : ↥J, 0 ≤ W ℓ.val ω :=
      ae_all_iff.mpr fun ℓ => access_window_bound_nonneg hPF hp hMoment hμ hDefect
        D I hdiv o c π ℓ.val
    exact hp.mono fun ω h ℓ hℓ => h ⟨ℓ,hℓ⟩
  have hi : Integrable b (I.Q F) := integrable_finsetSum _ (fun ℓ hℓ => (hW ℓ hℓ).1)
  have hb : 0 ≤ᵐ[I.Q F] b := hpos.mono fun ω h => Finset.sum_nonneg fun ℓ hℓ => h ℓ hℓ
  have hm : (∫ ω, b ω ∂I.Q F) ≤ (J.card : ℝ)*(K*I.β) := by
    rw [integral_finsetSum _ (fun ℓ hℓ => (hW ℓ hℓ).1)]
    exact (Finset.sum_le_sum fun ℓ hℓ => (hW ℓ hℓ).2).trans_eq (by
      rw [Finset.sum_const,nsmul_eq_mul])
  have hdom : ∀ᵐ ω ∂I.Q F,
      RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (Recipes.Access.withPhases I π ω) ≤
        ENNReal.ofReal ((a : ℝ)*b ω) := by
    filter_upwards [hDom hPF hp hMoment hμ D I o c π,hpos] with ω hω hpos
    refine hω.trans_eq ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg a),ENNReal.ofReal_natCast]
    dsimp only [b]
    rw [ENNReal.ofReal_sum_of_nonneg (fun ℓ hℓ => hpos ℓ hℓ)]
    simp only [a,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,mul_assoc,J,W]
  have hbound : (a : ℝ)*((J.card : ℝ)*(K*I.β)) ≤ CU*I.β := by
    have hc : (J.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Recipes.Integrator.Envelope.nearLabels_card_le D.labelRadius c
    have hprod : (1+2*(J.card : ℝ))*(J.card : ℝ) ≤ (1+2*(N : ℝ))*(N : ℝ) :=
      mul_le_mul (by linarith only [hc]) hc (by positivity) (by positivity)
    have ht := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hprod (mul_nonneg hK I.β_pos.le))
      (Nat.cast_nonneg D.mult : (0 : ℝ) ≤ D.mult)
    dsimp only [CU,RealizedAccess.envelopeMeanConstant,
      Recipes.Integrator.Envelope.envelopeConstant,N,K] at ht ⊢
    push_cast [a] at *
    nlinarith only [ht]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((a : ℝ)*b ω) ∂I.Q F := lintegral_mono_ae hdom
    _ = ENNReal.ofReal (∫ ω, (a : ℝ)*b ω ∂I.Q F) :=
      (ofReal_integral_eq_lintegral_ofReal (hi.const_mul a)
        (hb.mono fun _ h => mul_nonneg (Nat.cast_nonneg a) h)).symm
    _ ≤ ENNReal.ofReal ((a : ℝ)*((J.card : ℝ)*(K*I.β))) := by
      rw [integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg a))
    _ ≤ ENNReal.ofReal (CU*I.β) := ENNReal.ofReal_le_ofReal hbound
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) I.β_pos.le)

/-- Discharge the previously listed source lemmas. -/
theorem access_envelope_mean :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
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
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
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
                    ENNReal.ofReal (C * I.β)) :=
  access_envelope_mean_obligation @AhlbergHoffman.Strict.R415.Closure.access_window_domination @AhlbergHoffman.Strict.R415.Closure.access_period_defect_template_moments @AhlbergHoffman.Strict.R415.Closure.access_marked_errors_template_moments @AhlbergHoffman.Strict.R415.Closure.local_U_agrees

end AhlbergHoffman.Strict.R415.Closure
