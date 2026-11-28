/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J8.O017
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J8.O019
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J9.O020
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCuts.CutEventProbability

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `uniform_cut_event_probability`. -/
theorem uniform_cut_event_probability_obligation
    (hO017 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.cut_objective_mean)
    (hO019 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.selected_cut_power_tail)
    (hO020 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_cut_event) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign) (H : ℕ) (Cnet : ℝ)
  (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet)
  (_hsep :
    (2 : ℕ) * (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.envelopeRadius D H + D.supportRadius + (2 : ℕ)) ≤
      D.separation)
  (_hne : (AhlbergHoffman.Strict.R415.Recipes.Access.separatedTuples D).Nonempty) (L : ℕ) (lam : ℝ)
  (_hlam : (0 : ℝ) < lam)
  (_hγ :
    Max.max (AhlbergHoffman.Strict.R415.P10.initializationExponent p) (AhlbergHoffman.Strict.chi p) < D.gaugeExponent)
  (_hbalance : (2 : ℝ) * (↑L : ℝ) + (10 : ℝ) < (↑(↑D.candidates : ℕ) : ℝ) * ((1 : ℝ) - D.gaugeExponent)),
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
          I.plan.lengthPower = L →
            AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
              N I.f I.plan I.C ≤ (↑I.n : ℕ) →
                (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
                    (↑(↑I.n : ℕ) : ℝ) →
                  ∀ (o : Fin (2 : ℕ)),
                    (I.Q F : (a : Set I.Ω) → ENNReal)
                        (AhlbergHoffman.Strict.R415.Closure.sourceCutEvent hPF hp hMoment hμ D I o
                            ((↑I.n : ℕ) ^ (I.plan.lengthPower + (5 : ℕ))) lam)ᶜ ≤
                      ENNReal.ofReal (1 / 32 : ℝ)) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ D H Cnet hH hC hsep hne L lam hlam hγ hbalance
  have hm : (0 : ℝ) < ((D.candidates : ℕ) : ℝ) := by exact_mod_cast D.candidates.pos
  have hγ1 : D.gaugeExponent < 1 := by
    by_contra h
    have h1 : ((D.candidates : ℕ) : ℝ) * (1 - D.gaugeExponent) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hm.le (by linarith [not_lt.mp h])
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨A, hA, N₁, h17⟩ := hO017 hPF hp hMoment hAtom hμ D H Cnet hH hC hγ hγ1
  have hδ : 0 < (1 - D.gaugeExponent) * ((D.candidates : ℕ) : ℝ) - (2 * (L : ℝ) + 10) := by
    linarith
  obtain ⟨M₀, hM₀⟩ := Proofs.PilotCuts.exists_small_tail
    (9 * ((Recipes.Access.separatedTuples D).card : ℝ) * (A / lam) ^ (D.candidates : ℕ)) _ hδ
  refine ⟨fun f pl C => max (N₁ f pl C) (max M₀ 1), ?_⟩
  intro S I hHI hCI hRun hLP hdiv hN hfine o
  have hN₁ : N₁ I.f I.plan I.C ≤ (I.n : ℕ) := (le_max_left _ _).trans hN
  have hM : M₀ ≤ (I.n : ℕ) := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hn1 : 1 ≤ (I.n : ℕ) := I.n.pos
  have hτ : 0 < lam * ((I.n : ℕ) : ℝ) / Recipes.Access.gaugeNorm D I :=
    div_pos (mul_pos hlam (by exact_mod_cast I.n.pos)) (Recipes.Access.gaugeNorm_pos D I)
  have hH' : 66 ≤ I.plan.H := hHI ▸ hH
  have hC' : 100 ≤ I.plan.Cnet := hCI ▸ hC
  have hsep' : 2 * (RealizedAccess.envelopeRadius D I.plan.H + D.supportRadius + 2) ≤
      D.separation := hHI ▸ hsep
  have hB := fun c π => hO019 hPF hp hMoment hAtom hμ D I hH' hC' hdiv hfine hsep' hne o c A
    (lam * ((I.n : ℕ) : ℝ) / Recipes.Access.gaugeNorm D I) hA.le hτ
    (fun d π' => h17 S I hHI hCI hRun hdiv hN₁ hfine o d π') π
  have hE := hO020 hPF hp hMoment hAtom hμ D I o ((I.n : ℕ) ^ (I.plan.lengthPower + 5)) lam
  refine (Proofs.PilotCuts.sourceCutEvent_compl_le hPF hp hMoment hμ D I o _ lam hE hB).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [Recipes.Access.card_cellBox, hLP]
  have htail := Proofs.PilotCuts.cutEvent_tail_le (I.n : ℕ) L (D.candidates : ℕ) hn1
    (γ := D.gaugeExponent) hA.le hlam (Nat.cast_nonneg (Recipes.Access.separatedTuples D).card)
  refine le_trans ?_ (hM₀ ((I.n : ℕ) : ℝ) (by exact_mod_cast hM))
  refine le_of_eq_of_le ?_ htail
  rfl

/-- Discharge the previously listed source lemmas. -/
theorem uniform_cut_event_probability :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign) (H : ℕ) (Cnet : ℝ)
  (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet)
  (_hsep :
    (2 : ℕ) * (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.envelopeRadius D H + D.supportRadius + (2 : ℕ)) ≤
      D.separation)
  (_hne : (AhlbergHoffman.Strict.R415.Recipes.Access.separatedTuples D).Nonempty) (L : ℕ) (lam : ℝ)
  (_hlam : (0 : ℝ) < lam)
  (_hγ :
    Max.max (AhlbergHoffman.Strict.R415.P10.initializationExponent p) (AhlbergHoffman.Strict.chi p) < D.gaugeExponent)
  (_hbalance : (2 : ℝ) * (↑L : ℝ) + (10 : ℝ) < (↑(↑D.candidates : ℕ) : ℝ) * ((1 : ℝ) - D.gaugeExponent)),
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
          I.plan.lengthPower = L →
            AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
              N I.f I.plan I.C ≤ (↑I.n : ℕ) →
                (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
                    (↑(↑I.n : ℕ) : ℝ) →
                  ∀ (o : Fin (2 : ℕ)),
                    (I.Q F : (a : Set I.Ω) → ENNReal)
                        (AhlbergHoffman.Strict.R415.Closure.sourceCutEvent hPF hp hMoment hμ D I o
                            ((↑I.n : ℕ) ^ (I.plan.lengthPower + (5 : ℕ))) lam)ᶜ ≤
                      ENNReal.ofReal (1 / 32 : ℝ)) :=
  uniform_cut_event_probability_obligation @AhlbergHoffman.Strict.R415.Closure.cut_objective_mean @AhlbergHoffman.Strict.R415.Closure.selected_cut_power_tail @AhlbergHoffman.Strict.R415.Closure.measurable_cut_event

end AhlbergHoffman.Strict.R415.Closure
