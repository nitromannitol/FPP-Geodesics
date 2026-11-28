/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O006
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O010
public import AhlbergHoffman.Strict.R415.Closure.Defs.MomentReduction
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O012Parts
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessEnvelope
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `gauge_envelope_sublinear_mean`. MI enters at `min p 2` in the raw-cost and
centered-gauge parts; here `α = (χ(min p 2) + γ)/2 < γ` (`gauge_metric_exponents`) and, past the
threshold, `β ≤ 2 C n^{initializationExponent p} ≤ n^γ`, so the constant is `2 (C_a + C_b)`.
Proved from `local_V_agrees`, `raw_cost_envelope_mean` and `centered_gauge_envelope_mean`. -/
theorem gauge_envelope_sublinear_mean_obligation
    (hO010 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.local_V_agrees)
    (hO012a : closure_statement% @AhlbergHoffman.Strict.R415.Closure.raw_cost_envelope_mean)
    (hO012b : closure_statement% @AhlbergHoffman.Strict.R415.Closure.centered_gauge_envelope_mean) :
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
  ∃ (C : ℝ),
    (0 : ℝ) < C ∧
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
                      ∫⁻ (ω : I.Ω),
                          AhlbergHoffman.Strict.R415.Closure.RealizedAccess.localV hPF hp hMoment hμ D I o c
                            (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) ∂I.Q F ≤
                        ENNReal.ofReal (C * (↑(↑I.n : ℕ) : ℝ) ^ D.gaugeExponent)) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ D H Cnet hH hC hγ hγ1
  obtain ⟨hα, hαγ, hα1⟩ := gauge_metric_exponents hγ hγ1
  obtain ⟨CA, hCA, NA, hNA⟩ := hO012a hPF hp hMoment hAtom hμ D H Cnet hH hC hα hα1
  obtain ⟨CB, hCB, NB, hNB⟩ := hO012b hPF hp hMoment hAtom hμ D H Cnet hH hC hα hα1
  have hinit : AhlbergHoffman.Strict.R415.P10.initializationExponent p < D.gaugeExponent :=
    (le_max_left _ _).trans_lt hγ
  let N3 : ℝ → ℕ := fun C =>
    ⌈(2 * C) ^ (1 / (D.gaugeExponent - AhlbergHoffman.Strict.R415.P10.initializationExponent p))⌉₊
  refine ⟨2 * (CA + CB), by positivity, fun f b C => max (max (NA f b C) (NB f b C)) (N3 C), ?_⟩
  intro S I hHI hCI hRun hdiv hN hfine o c π
  have hNA' : NA I.f I.plan I.C ≤ (I.n : ℕ) := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNB' : NB I.f I.plan I.C ≤ (I.n : ℕ) := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : N3 I.C ≤ (I.n : ℕ) := (le_max_right _ _).trans hN
  have hβ := beta_le_rpow_of_threshold I hinit hN3
  have hn1 : (1 : ℝ) ≤ ((I.n : ℕ) : ℝ) := by exact_mod_cast I.n.pos
  have hαle : ((I.n : ℕ) : ℝ) ^ ((AhlbergHoffman.Strict.chi (min p 2) + D.gaugeExponent) / 2) ≤
      ((I.n : ℕ) : ℝ) ^ D.gaugeExponent := Real.rpow_le_rpow_of_exponent_le hn1 hαγ.le
  have hβ0 := I.β_pos.le
  have hpow0 : 0 ≤ ((I.n : ℕ) : ℝ) ^ ((AhlbergHoffman.Strict.chi (min p 2) + D.gaugeExponent) / 2) :=
    Real.rpow_nonneg (by positivity) _
  rw [lintegral_congr_ae (hO010 hPF hp hMoment hAtom hμ D I (hHI ▸ hH) (hCI ▸ hC)
    hdiv hfine o c π)]
  unfold RealizedAccess.gaugeEnvelope
  have hmB : Measurable (fun ω => ∑ ℓ ∈ AhlbergHoffman.Strict.R415.Recipes.Access.nearLabels
      D.labelRadius c, ⨆ (u : ℝ)
      (_ : RealizedAccess.InWindow I o D.window ℓ c
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) u),
      ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ
          (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) u -
        RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) :=
    (Finset.measurable_sum _ fun l _ =>
      Proofs.PilotAccess.measurable_centeredGaugeSup hPF hp hMoment hμ D I o c l).comp
        (AhlbergHoffman.Strict.R415.Recipes.Access.measurable_withPhases I π)
  rw [lintegral_add_left hmB]
  calc _ ≤ ENNReal.ofReal (CB * (I.β + ((I.n : ℕ) : ℝ) ^
          ((AhlbergHoffman.Strict.chi (min p 2) + D.gaugeExponent) / 2))) +
        ENNReal.ofReal (CA * (I.β + ((I.n : ℕ) : ℝ) ^
          ((AhlbergHoffman.Strict.chi (min p 2) + D.gaugeExponent) / 2))) :=
        add_le_add (hNB S I hHI hCI hRun hdiv hNB' hfine o c π)
          (hNA S I hHI hCI hRun hdiv hNA' hfine o c π)
    _ = ENNReal.ofReal ((CB + CA) *
          (I.β + ((I.n : ℕ) : ℝ) ^ ((AhlbergHoffman.Strict.chi (min p 2) + D.gaugeExponent) / 2))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
    _ ≤ ENNReal.ofReal (2 * (CA + CB) * ((I.n : ℕ) : ℝ) ^ D.gaugeExponent) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add hβ hαle)
          (by positivity : (0 : ℝ) ≤ CB + CA)]

/-- Discharge the previously listed source lemmas. -/
theorem gauge_envelope_sublinear_mean :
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
  ∃ (C : ℝ),
    (0 : ℝ) < C ∧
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
                      ∫⁻ (ω : I.Ω),
                          AhlbergHoffman.Strict.R415.Closure.RealizedAccess.localV hPF hp hMoment hμ D I o c
                            (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) ∂I.Q F ≤
                        ENNReal.ofReal (C * (↑(↑I.n : ℕ) : ℝ) ^ D.gaugeExponent)) :=
  gauge_envelope_sublinear_mean_obligation @AhlbergHoffman.Strict.R415.Closure.local_V_agrees
    @AhlbergHoffman.Strict.R415.Closure.raw_cost_envelope_mean
    @AhlbergHoffman.Strict.R415.Closure.centered_gauge_envelope_mean

end AhlbergHoffman.Strict.R415.Closure
