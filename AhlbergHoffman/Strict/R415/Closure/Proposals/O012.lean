/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O012
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessEnvelope
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
import Mathlib.Tactic

/-! # The gauge envelope mean bound from its two summands

`gauge_envelope_sublinear_mean` bounds the mean of `RealizedAccess.gaugeEnvelope` in each template
world `o`. Its gauges are the phased gauges of the actual marked labels, and its centering is
`gaugeCentering I o`. It has the run condition of `gauge_increment_mean`, and MI enters at `min p 2`
(`miAllPairsLower_min_two`, `gauge_metric_exponents`).

This module splits the bound along the two summands of `gaugeEnvelope`. Both parts keep its binders,
run condition and threshold form; the exponent is any `α ∈ (chi (min p 2), 1)`.
* `raw_cost_envelope_mean`: the window suprema of the absolute raw signed costs have mean
  `≤ C (β + n^α)`. Here `K_n` is the vertex deficit (`allPairsLowerDeficit` of the template
  environment, law `P`, MI at `min p 2`), not an edge maximum. Every forward subinterval has
  `Q_n ≥ -K_n`, and a window cost is at most its complete periods plus `4 K_n`.
* `centered_gauge_envelope_mean`: the window suprema of `|gauge − gaugeCentering I o|` have mean
  `≤ C (β + n^α)`. Interpolation reduces the window supremum to the marks, the raw window bound and
  the corrected periods (`envelopeWindowBound`). The marks use the phased bounded-trip representation
  at fixed phases (the network comparison, kernel norm `≤ 2`, plus the centering comparison), with
  `gauge_increment_mean` for the label increments.
* `gauge_envelope_sublinear_mean_of_parts`: the bound follows from `local_V_agrees` and the two parts
  with `α = (chi (min p 2) + γ)/2`. The threshold also makes
  `β ≤ 2 C n^{initializationExponent p} ≤ n^γ`, so the constant is `2 (C_a + C_b)`.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Proposals.O012
open Integrator Recipes Recipes.Access

/-- **Raw cost envelope mean.** Window suprema of the absolute raw signed costs in template world `o`. -/
def raw_cost_envelope_mean : Prop :=
  ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (_hPF : AhlbergHoffman.IsIIDWeights P F) (_hp : (1 : ℝ) < p)
  (_hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (_hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet) {α : ℝ}
  (_hα : AhlbergHoffman.Strict.chi (min p 2) < α) (_hα1 : α < 1),
  ∃ (C : ℝ), (0 : ℝ) < C ∧
    ∃ (N : (f : AhlbergHoffman.Strict.FlatFace μ) → AhlbergHoffman.Strict.R415.Integrator.Plan f → ℝ → ℕ),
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
        N I.f I.plan I.C ≤ (↑I.n : ℕ) →
        (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
          (↑(↑I.n : ℕ) : ℝ) →
        ∀ (o : Fin (2 : ℕ)) (c : ℤ × ℤ)
          (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
          ∫⁻ (ω : I.Ω), (∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ) (t : ℝ)
            (_ : RealizedAccess.InWindow I o D.window ℓ c (withPhases I π ω) u ∧
              RealizedAccess.InWindow I o D.window ℓ c (withPhases I π ω) t),
            ENNReal.ofReal |P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o (withPhases I π ω))
              (RealizedAccess.road I o ℓ (withPhases I π ω)) u t|) ∂I.Q F ≤
            ENNReal.ofReal (C * (I.β + (↑(↑I.n : ℕ) : ℝ) ^ α))

/-- **Centered gauge envelope mean.** Window suprema of the absolute centered gauges in template world `o`. -/
def centered_gauge_envelope_mean : Prop :=
  ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet) {α : ℝ}
  (_hα : AhlbergHoffman.Strict.chi (min p 2) < α) (_hα1 : α < 1),
  ∃ (C : ℝ), (0 : ℝ) < C ∧
    ∃ (N : (f : AhlbergHoffman.Strict.FlatFace μ) → AhlbergHoffman.Strict.R415.Integrator.Plan f → ℝ → ℕ),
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
        N I.f I.plan I.C ≤ (↑I.n : ℕ) →
        (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
          (↑(↑I.n : ℕ) : ℝ) →
        ∀ (o : Fin (2 : ℕ)) (c : ℤ × ℤ)
          (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
          ∫⁻ (ω : I.Ω), (∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ)
            (_ : RealizedAccess.InWindow I o D.window ℓ c (withPhases I π ω) u),
            ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ (withPhases I π ω) u -
              RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) ∂I.Q F ≤
            ENNReal.ofReal (C * (I.β + (↑(↑I.n : ℕ) : ℝ) ^ α))

/-- `β ≤ n^γ` once `n^{γ - initializationExponent p} ≥ 2 C`. -/
theorem beta_le_rpow {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
    {S : Schedule μ} (I : Run P p S) {γ : ℝ} (hγ : P10.initializationExponent p < γ)
    (hn : ⌈(2 * I.C) ^ (1 / (γ - P10.initializationExponent p))⌉₊ ≤ (I.n : ℕ)) :
    I.β ≤ ((I.n : ℕ) : ℝ) ^ γ := by
  set δ := γ - P10.initializationExponent p with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hC : 0 ≤ 2 * I.C := by linarith [I.hC]
  have hn0 : (0 : ℝ) < ((I.n : ℕ) : ℝ) := by exact_mod_cast I.n.pos
  have hx : (2 * I.C) ^ (1 / δ) ≤ ((I.n : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hpow : 2 * I.C ≤ ((I.n : ℕ) : ℝ) ^ δ := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hC _) hx hδ.le
    rwa [← Real.rpow_mul hC, one_div_mul_cancel hδ.ne', Real.rpow_one] at h
  have hsplit : ((I.n : ℕ) : ℝ) ^ γ =
      ((I.n : ℕ) : ℝ) ^ P10.initializationExponent p * ((I.n : ℕ) : ℝ) ^ δ := by
    rw [← Real.rpow_add hn0, hδdef, add_sub_cancel]
  have hup : I.β ≤ 2 * I.C * ((I.n : ℕ) : ℝ) ^ P10.initializationExponent p := I.upper
  rw [hsplit]
  calc I.β ≤ 2 * I.C * ((I.n : ℕ) : ℝ) ^ P10.initializationExponent p := hup
    _ ≤ ((I.n : ℕ) : ℝ) ^ δ * ((I.n : ℕ) : ℝ) ^ P10.initializationExponent p :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hn0.le _)
    _ = _ := mul_comm _ _

/-- **The gauge envelope mean bound from its two summands**: `gauge_envelope_sublinear_mean` follows from
`local_V_agrees`, `raw_cost_envelope_mean` and `centered_gauge_envelope_mean`. -/
theorem gauge_envelope_sublinear_mean_of_parts
    (hO010 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.local_V_agrees)
    (hA : raw_cost_envelope_mean) (hB : centered_gauge_envelope_mean) :
    closure_statement% @AhlbergHoffman.Strict.R415.Closure.gauge_envelope_sublinear_mean := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ D H Cnet hH hC hγ hγ1
  obtain ⟨hα, hαγ, hα1⟩ := gauge_metric_exponents hγ hγ1
  obtain ⟨CA, hCA, NA, hNA⟩ := hA hPF hp hMoment hAtom hμ D H Cnet hH hC hα hα1
  obtain ⟨CB, hCB, NB, hNB⟩ := hB hPF hp hMoment hAtom hμ D H Cnet hH hC hα hα1
  have hinit : P10.initializationExponent p < D.gaugeExponent := (le_max_left _ _).trans_lt hγ
  let N3 : ℝ → ℕ := fun C =>
    ⌈(2 * C) ^ (1 / (D.gaugeExponent - P10.initializationExponent p))⌉₊
  refine ⟨2 * (CA + CB), by positivity, fun f b C => max (max (NA f b C) (NB f b C)) (N3 C), ?_⟩
  intro S I hHI hCI hRun hdiv hN hfine o c π
  have hNA' : NA I.f I.plan I.C ≤ (I.n : ℕ) := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNB' : NB I.f I.plan I.C ≤ (I.n : ℕ) := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : N3 I.C ≤ (I.n : ℕ) := (le_max_right _ _).trans hN
  have hβ := beta_le_rpow I hinit hN3
  have hn1 : (1 : ℝ) ≤ ((I.n : ℕ) : ℝ) := by exact_mod_cast I.n.pos
  have hαle : ((I.n : ℕ) : ℝ) ^ ((chi (min p 2) + D.gaugeExponent) / 2) ≤
      ((I.n : ℕ) : ℝ) ^ D.gaugeExponent := Real.rpow_le_rpow_of_exponent_le hn1 hαγ.le
  have hβ0 := I.β_pos.le
  have hpow0 : 0 ≤ ((I.n : ℕ) : ℝ) ^ ((chi (min p 2) + D.gaugeExponent) / 2) :=
    Real.rpow_nonneg (by positivity) _
  rw [lintegral_congr_ae (hO010 hPF hp hMoment hAtom hμ D I (hHI ▸ hH) (hCI ▸ hC)
    hdiv hfine o c π)]
  unfold RealizedAccess.gaugeEnvelope
  have hmB : Measurable (fun ω => ∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ)
      (_ : RealizedAccess.InWindow I o D.window ℓ c (withPhases I π ω) u),
      ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ (withPhases I π ω) u -
        RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) :=
    (Finset.measurable_sum _ fun l _ =>
      Proofs.PilotAccess.measurable_centeredGaugeSup hPF hp hMoment hμ D I o c l).comp
        (measurable_withPhases I π)
  rw [lintegral_add_left hmB]
  calc _ ≤ ENNReal.ofReal (CB * (I.β + ((I.n : ℕ) : ℝ) ^ ((chi (min p 2) + D.gaugeExponent) / 2))) +
        ENNReal.ofReal (CA * (I.β + ((I.n : ℕ) : ℝ) ^ ((chi (min p 2) + D.gaugeExponent) / 2))) :=
        add_le_add (hNB S I hHI hCI hRun hdiv hNB' hfine o c π)
          (hNA S I hHI hCI hRun hdiv hNA' hfine o c π)
    _ = ENNReal.ofReal ((CB + CA) *
          (I.β + ((I.n : ℕ) : ℝ) ^ ((chi (min p 2) + D.gaugeExponent) / 2))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
    _ ≤ ENNReal.ofReal (2 * (CA + CB) * ((I.n : ℕ) : ℝ) ^ D.gaugeExponent) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add hβ hαle)
          (by positivity : (0 : ℝ) ≤ CB + CA)]

end AhlbergHoffman.Strict.R415.Closure.Proposals.O012
