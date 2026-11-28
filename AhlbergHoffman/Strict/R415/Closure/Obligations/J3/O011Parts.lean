/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Envelope
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O006
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessWindow
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.PeriodDefect
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.MarkedErrors

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access
open RealizedAccess
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

include hPF hp hMoment hμ

/-- **Window domination** (`access_window_domination`). Version of the almost-sure window
domination of the access envelope and of `interpolation_error_window`. The auxiliary sum may be
nonlocal. -/
theorem access_window_domination (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (c : ℤ × ℤ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F,
      RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π ω) ≤
        (D.mult : ℝ≥0∞)*(1+2*((nearLabels D.labelRadius c).card : ℝ≥0∞))*
          ∑ ℓ ∈ nearLabels D.labelRadius c,
            ENNReal.ofReal (envelopeWindowBound hPF hp hMoment hμ D I o c π ℓ ω) := by
  exact Proofs.PilotAccess.accessEnvelope_window_le hPF hp hMoment hμ D I o c π

/-- **Template moments of the period defects** (`access_period_defect_template_moments`). Version of
the moment bounds of the access period defects and of `LocalComparison.phasePeriodDefect_moments`
for the actual primary/template copy. Only phase divisibility is needed for these period moments. -/
theorem access_period_defect_template_moments (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2)
    (ℓ : RoadLabel) (k : ℤ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    Integrable (fun ω => envelopePeriodDefect hPF hp hMoment hμ I o ℓ k (withPhases I π ω))
      (I.Q F) ∧
    (∀ᵐ ω ∂I.Q F, 0 ≤ envelopePeriodDefect hPF hp hMoment hμ I o ℓ k (withPhases I π ω)) ∧
    (∫ ω, envelopePeriodDefect hPF hp hMoment hμ I o ℓ k (withPhases I π ω) ∂I.Q F) ≤ I.β := by
  exact Proofs.PilotAccess.period_defect_template_moments hPF hp hMoment hμ I hdiv o ℓ k π

/-- **Template moments of the marked errors** (`access_marked_errors_template_moments`). Finite
chains from the actual marked labels to the cell reference, at fixed phases, then offset averaging,
with the explicit fixed-phase coefficient of the finite-cell comparison. The existential statement
`gauge_increment_mean` alone would hide its constant; the explicit coefficient retains the uniform
`H`/`Cnet` bound needed before quantifying over faces. -/
theorem access_marked_errors_template_moments_obligation
    (_hO006 : closure_statement% @gauge_increment_mean)
    (hP026 : closure_statement% @phased_fixedPhaseComparison)
    (D : AccessDesign) (I : Run P p S) (hRun : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q)) (o : Fin 2) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ℓ : RoadLabel)
    (hℓ : ℓ ∈ nearLabels D.labelRadius c) (k : ℤ)
    (hk : k ∈ Finset.Icc (envelopeWindowStart I o D.window ℓ c π)
      (envelopeWindowStart I o D.window ℓ c π + Recipes.Integrator.Envelope.windowSpan D.window+1)) :
    Integrable (fun ω => envelopeMarkedError hPF hp hMoment hμ I o c ℓ k (withPhases I π ω))
      (I.Q F) ∧
    (∫ ω, envelopeMarkedError hPF hp hMoment hμ I o c ℓ k (withPhases I π ω) ∂I.Q F) ≤
      envelopeIncrementConstant D I.plan.H I.plan.Cnet*I.β := by
  exact Proofs.PilotAccess.marked_error_template_moments hPF hp hMoment hμ I hRun.2.2.2.1.2.2.1 π
    (fun a L L' hLL' z hz hd => hP026 hPF hp hMoment hμ S I hRun a π L L' hLL' z hz hd)
    (by linarith [hRun.2.2.2.1.2.1]) D o c ℓ hℓ k hk

/-- Discharge the full, closed comparison producers. -/
theorem access_marked_errors_template_moments
    (D : AccessDesign) (I : Run P p S) (hRun : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q)) (o : Fin 2) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ℓ : RoadLabel)
    (hℓ : ℓ ∈ nearLabels D.labelRadius c) (k : ℤ)
    (hk : k ∈ Finset.Icc (envelopeWindowStart I o D.window ℓ c π)
      (envelopeWindowStart I o D.window ℓ c π + Recipes.Integrator.Envelope.windowSpan D.window+1)) :
    Integrable (fun ω => envelopeMarkedError hPF hp hMoment hμ I o c ℓ k (withPhases I π ω))
      (I.Q F) ∧
    (∫ ω, envelopeMarkedError hPF hp hMoment hμ I o c ℓ k (withPhases I π ω) ∂I.Q F) ≤
      envelopeIncrementConstant D I.plan.H I.plan.Cnet*I.β :=
  access_marked_errors_template_moments_obligation hPF hp hMoment hμ @gauge_increment_mean
    @phased_fixedPhaseComparison D I hRun o c π ℓ hℓ k hk

/-- Finite-sum bound from the moment statements for the period defects and the marked errors. -/
theorem access_window_bound_moments
    (hDefect : closure_statement% @access_period_defect_template_moments)
    (hError : closure_statement% @access_marked_errors_template_moments)
    (D : AccessDesign) (I : Run P p S) (hRun : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q))
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ℓ : RoadLabel)
    (hℓ : ℓ ∈ nearLabels D.labelRadius c) :
    Integrable (envelopeWindowBound hPF hp hMoment hμ D I o c π ℓ) (I.Q F) ∧
      (∫ ω, envelopeWindowBound hPF hp hMoment hμ D I o c π ℓ ω ∂I.Q F) ≤
        (5*((Recipes.Integrator.Envelope.windowSpan D.window : ℝ)+1)+
          6*((Recipes.Integrator.Envelope.windowSpan D.window : ℝ)+2)*
            envelopeIncrementConstant D I.plan.H I.plan.Cnet)*I.β := by
  let A := envelopeWindowStart I o D.window ℓ c π
  let m := Recipes.Integrator.Envelope.windowSpan D.window
  have hD (k : ℤ) := hDefect hPF hp hMoment hμ I hdiv o ℓ k π
  have hE (k : ℤ) (hk : k ∈ Finset.Icc A (A+m+1)) :=
    hError hPF hp hMoment hμ D I hRun o c π ℓ hℓ k hk
  have hiD := integrable_finsetSum (Finset.Icc A (A+m)) (fun k _ => (hD k).1)
  have hiE := integrable_finsetSum (Finset.Icc A (A+m+1)) (fun k hk => (hE k hk).1)
  have hmD : (∫ ω, ∑ k ∈ Finset.Icc A (A+m),
      envelopePeriodDefect hPF hp hMoment hμ I o ℓ k (withPhases I π ω) ∂I.Q F) ≤
        ((m : ℝ)+1)*I.β := by
    rw [integral_finsetSum _ (fun k _ => (hD k).1)]
    refine (Finset.sum_le_sum (fun k _ => (hD k).2.2)).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    congr 1
    have hc : (Finset.Icc A (A+m)).card = m+1 := by rw [Int.card_Icc]; omega
    rw [hc,Nat.cast_add,Nat.cast_one]
  have hmE : (∫ ω, ∑ k ∈ Finset.Icc A (A+m+1),
      envelopeMarkedError hPF hp hMoment hμ I o c ℓ k (withPhases I π ω) ∂I.Q F) ≤
        ((m : ℝ)+2)*(envelopeIncrementConstant D I.plan.H I.plan.Cnet*I.β) := by
    rw [integral_finsetSum _ (fun k hk => (hE k hk).1)]
    refine (Finset.sum_le_sum (fun k hk => (hE k hk).2)).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    congr 1
    have hc : (Finset.Icc A (A+m+1)).card = m+2 := by rw [Int.card_Icc]; omega
    rw [hc,Nat.cast_add,Nat.cast_ofNat]
  change Integrable (fun ω => 5*(∑ k ∈ Finset.Icc A (A+m), _) +
    6*(∑ k ∈ Finset.Icc A (A+m+1), _)) (I.Q F) ∧ _
  refine ⟨(hiD.const_mul 5).add (hiE.const_mul 6), ?_⟩
  change (∫ ω, 5*(∑ k ∈ Finset.Icc A (A+m), _) +
    6*(∑ k ∈ Finset.Icc A (A+m+1), _) ∂I.Q F) ≤ _
  rw [integral_add (hiD.const_mul 5) (hiE.const_mul 6),integral_const_mul,integral_const_mul]
  dsimp only [m] at hmD hmE
  nlinarith only [hmD,hmE]

/-- Nonnegativity uses only the period-defect moments and the absolute errors.
No raw-cost locality is asserted. -/
theorem access_window_bound_nonneg
    (hDefect : closure_statement% @access_period_defect_template_moments)
    (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ℓ : RoadLabel) :
    ∀ᵐ ω ∂I.Q F, 0 ≤ envelopeWindowBound hPF hp hMoment hμ D I o c π ℓ ω := by
  have hD : ∀ᵐ ω ∂I.Q F, ∀ k : ℤ,
      0 ≤ envelopePeriodDefect hPF hp hMoment hμ I o ℓ k (withPhases I π ω) :=
    ae_all_iff.mpr fun k => (hDefect hPF hp hMoment hμ I hdiv o ℓ k π).2.1
  filter_upwards [hD] with ω hω
  unfold envelopeWindowBound envelopeWindowDefects envelopeWindowErrors
  have hd := Finset.sum_nonneg (s := Finset.Icc
    (envelopeWindowStart I o D.window ℓ c π)
    (envelopeWindowStart I o D.window ℓ c π + Recipes.Integrator.Envelope.windowSpan D.window))
    (fun k _ => hω k)
  have he : 0 ≤ envelopeWindowErrors hPF hp hMoment hμ D I o c π ℓ ω :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  change 0 ≤ 5*(∑ k ∈ _, _) + 6*envelopeWindowErrors hPF hp hMoment hμ D I o c π ℓ ω
  linarith

end AhlbergHoffman.Strict.R415.Closure
