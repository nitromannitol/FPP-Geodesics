/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Initial
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.AccessTemplates
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J8.O017
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J8.O018
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J8.O019
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O033
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.Design2.ExteriorFactor
public import AhlbergHoffman.Strict.R415.Closure.Numeric.ChoiceExistence

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `access_tail_uniform` (uniform tail bound for the access estimates). -/
theorem access_tail_uniform_obligation
    (_hO017 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.cut_objective_mean)
    (_hO018 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.independent_cut_candidates)
    (hO019 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.selected_cut_power_tail)
    (hO033 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.collection_maximum_mean)
    (hRuns : closure_statement% @AhlbergHoffman.Strict.R415.Closure.source_run_condition_uniform) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  (_hnumeric :
    AhlbergHoffman.Strict.R415.Closure.OrderedNumeric hPF hp hMoment hμ
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ)),
  AhlbergHoffman.Strict.R415.Integrator.UniformBounds
    fun
      (x :
        AhlbergHoffman.Strict.R415.Integrator.ThresholdFamily
          (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants)
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Integrator.withThreshold
            (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants
            (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.plan x)) =>
    ∀ (a : Fin (↑I.plan.links : ℕ)),
      ∫⁻ (ω : I.Ω), (AhlbergHoffman.Strict.R415.Closure.fieldsAt hPF hp hMoment hμ I).tail a ω ∂I.Q F ≤
        ENNReal.ofReal (I.plan.e * (↑I.N : ℝ)) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ hnumeric
  classical
  obtain ⟨b₀, hb₀⟩ := hRuns hPF hp hMoment hAtom hμ hnumeric
  obtain ⟨-, hPB, hHC, -, -, -, hcand, -, -, -, -, -, hacc, hacc', -⟩ := hnumeric
  -- the exponent condition of the objective budget
  have hq : (1 : ℝ) < min p 2 := lt_min hp (by norm_num)
  have hI : P10.initializationExponent p < 1 := by
    unfold P10.initializationExponent
    refine max_lt ?_ ?_
    · rw [div_lt_one (by linarith)]
      linarith
    · linarith
  have hχ : chi p < 1 := by
    unfold chi
    rw [div_lt_one (by linarith)]
    linarith
  have hcond : max (P10.initializationExponent p) (chi p) < gaugeExponent p ∧
      gaugeExponent p < 1 := by
    have hM := max_lt hI hχ
    unfold gaugeExponent
    constructor <;> linarith
  -- the access constants, the objective budgets and their scales
  let κf := fun f r (o : Fin 2) => Classical.choose (hacc f r o)
  have hκf : ∀ f r o, (orderedData hPF hp hMoment hμ).access f r o = some (κf f r o) :=
    fun f r o => Classical.choose_spec (hacc f r o)
  have hex := fun f r (o : Fin 2) => cut_objective_mean hPF hp hMoment hAtom hμ
    (sourceDesign p ((orderedData hPF hp hMoment hμ).schedule.plan f r).g o
      ((orderedData hPF hp hMoment hμ).schedule.plan f r).H
      ((orderedData hPF hp hMoment hμ).candidates f r)) 66 100 (by norm_num) (by norm_num)
    hcond.1 hcond.2
  have hAeq : ∀ f r (o : Fin 2), objectiveBudget hPF hp hMoment hμ hAtom
      (sourceDesign p ((orderedData hPF hp hMoment hμ).schedule.plan f r).g o
        ((orderedData hPF hp hMoment hμ).schedule.plan f r).H
        ((orderedData hPF hp hMoment hμ).candidates f r)) = Classical.choose (hex f r o) := by
    intro f r o
    have hc : max (P10.initializationExponent p) (chi p) <
        (sourceDesign p ((orderedData hPF hp hMoment hμ).schedule.plan f r).g o
          ((orderedData hPF hp hMoment hμ).schedule.plan f r).H
          ((orderedData hPF hp hMoment hμ).candidates f r)).gaugeExponent ∧
        (sourceDesign p ((orderedData hPF hp hMoment hμ).schedule.plan f r).g o
          ((orderedData hPF hp hMoment hμ).schedule.plan f r).H
          ((orderedData hPF hp hMoment hμ).candidates f r)).gaugeExponent < 1 := hcond
    unfold objectiveBudget
    simp only [hc, and_self, ↓reduceDIte]
  let Nf := fun f r (o : Fin 2) => Classical.choose (Classical.choose_spec (hex f r o)).2
  have hNf := fun f r (o : Fin 2) => Classical.choose_spec (Classical.choose_spec (hex f r o)).2
  refine ⟨fun f r C c₀ hC hc₀ => ((b₀ f r C c₀ hC hc₀).1,
    ⟨max ((b₀ f r C c₀ hC hc₀).2 : ℕ)
      (max (Nf f r 0 f ((orderedData hPF hp hMoment hμ).schedule.plan f r) C)
      (max (Nf f r 1 f ((orderedData hPF hp hMoment hμ).schedule.plan f r) C)
      (max ((κf f r 0).scale ((orderedData hPF hp hMoment hμ).schedule.plan f r).e)
      (max ((κf f r 1).scale ((orderedData hPF hp hMoment hμ).schedule.plan f r).e)
        ⌈100 * (1 + ‖(((orderedData hPF hp hMoment hμ).schedule.plan f r).g.frame :
          AhlbergHoffman.Plane →L[ℝ] Fin 2 → ℝ)‖)⌉₊)))),
      lt_of_lt_of_le (b₀ f r C c₀ hC hc₀).2.pos (le_max_left _ _)⟩), ?_⟩
  intro t I hdivb hlargeb a
  have hl := (PNat.coe_le_coe _ _).2 hlargeb
  simp only [PNat.mk_coe, max_le_iff] at hl
  obtain ⟨hl₀, hN0, hN1, hs0, hs1, hfr⟩ := hl
  have hRun := hb₀ t I hdivb ((PNat.coe_le_coe _ _).1 hl₀)
  have hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) := hRun.2.2.2.1.2.2.1
  have hfine : (100 : ℝ) * (1 + ‖(I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin 2 → ℝ)‖) ≤
      ((I.n : ℕ) : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hfr)
  have hH66 : I.plan.H = 66 := (hHC I.f I.request).1
  have hC100 : I.plan.Cnet = 100 := (hHC I.f I.request).2.1
  have hH : 66 ≤ I.plan.H := hH66.ge
  have hC : (100 : ℝ) ≤ I.plan.Cnet := hC100.ge
  have hm4 : 4 ≤ (orderedData hPF hp hMoment hμ).candidates I.f I.request := (hcand I.f I.request).1
  have hN : ∀ o : Fin 2, Nf I.f I.request o I.f I.plan I.C ≤ (I.n : ℕ) := by
    intro o
    fin_cases o
    exacts [hN0, hN1]
  have hsc : ∀ o : Fin 2, (κf I.f I.request o).scale I.plan.e ≤ (I.n : ℕ) := by
    intro o
    fin_cases o
    exacts [hs0, hs1]
  set o := AhlbergHoffman.Strict.R415.Recipes.Links.templateOrientation I a with ho
  obtain ⟨hshape, hthr, hlen, hτ, hS, hr₀, hr, hr', hqκ, hC₀, hC₁, hAκ⟩ :=
    hacc' I.f I.request o (κf I.f I.request o) (hκf I.f I.request o)
  set D := designAt hPF hp hMoment hμ I o with hD
  have hside : Recipes.Access.AccessSide (κf I.f I.request o) (shapeAt hPF hp hMoment hμ I o) I :=
    ⟨(hPB I.f I.request).e_pos, hshape, hthr, hlen, hsc o⟩
  -- the tunnel collection
  have h10 : 10 * corridorMeanBudget hPF hp hMoment hμ I.plan.H I.plan.Cnet
      ((orderedData hPF hp hMoment hμ).candidates I.f I.request) I.f D ≤
      (κf I.f I.request o).C₀ := hC₀
  have h20 : 20 * corridorMeanBudget hPF hp hMoment hμ I.plan.H I.plan.Cnet
      ((orderedData hPF hp hMoment hμ).candidates I.f I.request) I.f D +
      endpointMeanBudget hPF hp hMoment hμ I.plan.H I.plan.Cnet I.f ≤
      (κf I.f I.request o).C₁ := hC₁
  have hY0 := Proofs.PilotCorridors2.tunnelCollection_realized hPF hp hMoment hμ D I o
    (fun z t => measurable_local_reward hPF hp hMoment hAtom hμ _ I o z t)
    (fun ν t v w w' => reward_template_laws hPF hp hMoment hAtom hμ I hH hC hdiv hfine o _ hm4
      v ν t w w')
    (C₀ := (κf I.f I.request o).C₀) (C₁ := (κf I.f I.request o).C₁)
    (fun ν t v L hL x => (hO033 hPF hp hMoment hAtom hμ I hH hC hRun hdiv hfine o _ hm4 v ν t L hL
      x).trans (ENNReal.ofReal_le_ofReal (by
        have hL0 : (0 : ℝ) ≤ L := by linarith
        have h1 := mul_le_mul_of_nonneg_right h10 hL0
        change 10 * corridorMeanBudget hPF hp hMoment hμ I.plan.H I.plan.Cnet
            ((orderedData hPF hp hMoment hμ).candidates I.f I.request) I.f D * L +
          20 * corridorMeanBudget hPF hp hMoment hμ I.plan.H I.plan.Cnet
            ((orderedData hPF hp hMoment hμ).candidates I.f I.request) I.f D +
          endpointMeanBudget hPF hp hMoment hμ I.plan.H I.plan.Cnet I.f ≤ _
        linarith)))
  have hY : Recipes.Access.TunnelCollection (I.Q F) (RealizedAccess.reward hPF hp hMoment hμ D I o)
      (κf I.f I.request o).r (κf I.f I.request o).S (κf I.f I.request o).r₀
      (κf I.f I.request o).C₀ (κf I.f I.request o).C₁ := by
    rw [hr, hS, hr₀]
    exact hY0
  -- the cut tails
  have hA0 : 0 ≤ objectiveBudget hPF hp hMoment hμ hAtom D := by
    have h := (Classical.choose_spec (hex I.f I.request o)).1.le
    rw [← hAeq I.f I.request o] at h
    exact h
  have hmean : ∀ (c : ℤ × ℤ) (π : WorldKey × ℤ × ℤ → Fin (I.plan.phaseSize : ℕ)),
      MeasureTheory.Integrable (fun ω => (RealizedAccess.objective hPF hp hMoment hμ D I o c
        (Recipes.Access.withPhases I π ω) : ℝ)) (I.Q F) ∧
      ∫ ω, (RealizedAccess.objective hPF hp hMoment hμ D I o c
        (Recipes.Access.withPhases I π ω) : ℝ) ∂I.Q F ≤ objectiveBudget hPF hp hMoment hμ hAtom D := by
    intro c π
    have h := hNf I.f I.request o _ I hH66 hC100 hRun hdiv (hN o) hfine o c π
    rw [← hAeq I.f I.request o] at h
    exact h
  have hsep : 2 * (RealizedAccess.envelopeRadius D I.plan.H + D.supportRadius + 2) ≤ D.separation :=
    Proofs.Design2.sourceDesign_sep_of_factor _ _ _ _
      (Proofs.Design2.exteriorGeometryFactor_run hPF hp hMoment hμ I
        (source_frame_exists hPF hp hMoment hμ I.f I.request) o)
  have hE0 := Proofs.PilotCorridors2.cutTails_realized hPF hp hMoment hμ D I o
    (RS := RealizedAccess.envelopeRadius D I.plan.H + D.supportRadius + 2) (by omega)
    (fun c => measurable_cut_objective hPF hp hMoment hAtom hμ _ I o c)
    (show 4 ≤ max 4 _ from le_max_left _ _) hA0
    (fun hne c π t ht => hO019 hPF hp hMoment hAtom hμ D I hH hC hdiv hfine hsep hne o c _ t hA0 ht
      (fun d π => hmean d π) π)
  have hE1 : Recipes.Access.CutTails (I.Q F) (RealizedAccess.error hPF hp hMoment hμ D I o)
      (Fintype.card (Recipes.Access.CutKeyIndex D
        (Fin (2 * (RealizedAccess.envelopeRadius D I.plan.H + D.supportRadius + 2) + 1)) →
          Fin (I.plan.phaseSize : ℕ)))
      (Recipes.Access.cutColorCount D (RealizedAccess.envelopeRadius D I.plan.H + D.supportRadius + 2))
      (κf I.f I.request o).A := by
    obtain ⟨Et, col, h1, h2, h3, h4⟩ := hE0
    refine ⟨Et, col, h1, h2, h3, fun ν z t ht => (h4 ν z t ht).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hAκ hAtom) (by positivity)))⟩
  have hE : Recipes.Access.CutTails (I.Q F) (RealizedAccess.error hPF hp hMoment hμ D I o)
      (κf I.f I.request o).r' (κf I.f I.request o).q (κf I.f I.request o).A := by
    rw [hr', hqκ]
    exact hE1
  show ∫⁻ ω, Recipes.Access.selectedTail (shapeAt hPF hp hMoment hμ I o) I.N I.plan.T
      (RealizedAccess.reward hPF hp hMoment hμ D I o)
      (RealizedAccess.error hPF hp hMoment hμ D I o) ω ∂I.Q F ≤ ENNReal.ofReal (I.plan.e * I.N)
  exact Proofs.PilotCorridors2.lintegral_selectedTail_realized hPF hp hMoment hμ D _ I o
    (κf I.f I.request o) hτ hside hY hE a

/-- Discharge the previously listed source lemmas. -/
theorem access_tail_uniform :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  (_hnumeric :
    AhlbergHoffman.Strict.R415.Closure.OrderedNumeric hPF hp hMoment hμ
      (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ)),
  AhlbergHoffman.Strict.R415.Integrator.UniformBounds
    fun
      (x :
        AhlbergHoffman.Strict.R415.Integrator.ThresholdFamily
          (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants)
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Integrator.withThreshold
            (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.constants
            (AhlbergHoffman.Strict.R415.Closure.orderedData hPF hp hMoment hμ).schedule.plan x)) =>
    ∀ (a : Fin (↑I.plan.links : ℕ)),
      ∫⁻ (ω : I.Ω), (AhlbergHoffman.Strict.R415.Closure.fieldsAt hPF hp hMoment hμ I).tail a ω ∂I.Q F ≤
        ENNReal.ofReal (I.plan.e * (↑I.N : ℝ)) :=
  access_tail_uniform_obligation @AhlbergHoffman.Strict.R415.Closure.cut_objective_mean @AhlbergHoffman.Strict.R415.Closure.independent_cut_candidates @AhlbergHoffman.Strict.R415.Closure.selected_cut_power_tail @AhlbergHoffman.Strict.R415.Closure.collection_maximum_mean @AhlbergHoffman.Strict.R415.Closure.source_run_condition_uniform

end AhlbergHoffman.Strict.R415.Closure
