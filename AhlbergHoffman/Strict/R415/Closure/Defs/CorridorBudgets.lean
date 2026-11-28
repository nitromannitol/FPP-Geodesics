/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O027
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O029

/-! # Corridor and endpoint mean budgets

The expected normalized corrected cost of a corridor connector is bounded by the local
envelopes and gauge increments of its unit periods and switches, and the signed
endpoint means by the access envelope and the period defects. Those constants
depend on the law (through the envelope lemma and the gauge increments). The two bounds
therefore give existential constants. The budgets of the collection bound and of the
numeric witness are the constants CHOSEN from these two statements, exactly as `objectiveBudget` is
chosen from its own bound and the structural budgets from the aligned theorems. Each budget is total:
off the statements' hypotheses (`F` not atomic at its essential infimum, `66 ≤ H`, `100 ≤ Cnet`)
its value is `1`. Law-free versions of these constants would not be derivable.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure

open Integrator Recipes Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The corridor mean constant chosen from the corridor-term mean bound, as a function of the face and the design. -/
def corridorMeanConstant (H : ℕ) (Cnet : ℝ) (m : ℕ) : FlatFace μ → AccessDesign → ℝ :=
  if h : F {Strict.weightEssInf F} < (1/2 : ℝ≥0∞) ∧ 66 ≤ H ∧ 100 ≤ Cnet then
    Classical.choose (corridor_terms_mean hPF hp hMoment h.1 hμ H Cnet h.2.1 h.2.2 m)
  else fun _ _ => 1

/-- **The corridor first-moment budget** of a design: the chosen constant times `Sp + 1`, with
`Sp = corridorSpacing D H`. -/
def corridorMeanBudget (H : ℕ) (Cnet : ℝ) (m : ℕ) (f : FlatFace μ) (D : AccessDesign) : ℝ :=
  corridorMeanConstant hPF hp hMoment hμ H Cnet m f D * (((corridorSpacing D H : ℕ) : ℝ) + 1)

/-- **The endpoint mean budget** chosen from the endpoint mean bound, as a function of the face. -/
def endpointMeanBudget (H : ℕ) (Cnet : ℝ) (f : FlatFace μ) : ℝ :=
  if h : F {Strict.weightEssInf F} < (1/2 : ℝ≥0∞) ∧ 66 ≤ H ∧ 100 ≤ Cnet then
    Classical.choose (corridor_endpoint_signed_mean hPF hp hMoment h.1 hμ H Cnet h.2.1 h.2.2) f
  else 1

theorem corridorMeanConstant_pos (H : ℕ) (Cnet : ℝ) (m : ℕ) (f : FlatFace μ) (D : AccessDesign) :
    0 < corridorMeanConstant hPF hp hMoment hμ H Cnet m f D := by
  unfold corridorMeanConstant
  split_ifs with h
  · exact (Classical.choose_spec (corridor_terms_mean hPF hp hMoment h.1 hμ H Cnet h.2.1 h.2.2
      m)).1 f D
  · exact one_pos

theorem corridorMeanBudget_pos (H : ℕ) (Cnet : ℝ) (m : ℕ) (f : FlatFace μ) (D : AccessDesign) :
    0 < corridorMeanBudget hPF hp hMoment hμ H Cnet m f D :=
  mul_pos (corridorMeanConstant_pos hPF hp hMoment hμ H Cnet m f D) (by positivity)

/-- **The chosen corridor budget bounds every raw corridor term's mean** (the conclusion of the
corridor mean bound at the chosen constant). -/
theorem corridorMeanBudget_spec
    (hAtom : F {Strict.weightEssInf F} < (1 / 2 : ℝ≥0∞)) {S : Schedule μ} (I : Run P p S)
    (hH : 66 ≤ I.plan.H) (hC : (100 : ℝ) ≤ I.plan.Cnet)
    (hRun : 2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧ PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ ((I.n : ℕ) : ℝ))
    (o : Fin 2) (m : ℕ) (hm : 4 ≤ m)
    (v : Fin 2 → Fin (corridorSpacing (sourceDesign p I.plan.g o I.plan.H m) I.plan.H : ℕ))
    (t : Fin (sourceDesign p I.plan.g o I.plan.H m).τ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (e : CorridorTerm) :
    ∫ ω, RealizedAccess.rawTerm hPF hp hMoment hμ (sourceDesign p I.plan.g o I.plan.H m) I o
        ((sourceDesign p I.plan.g o I.plan.H m).type t)
        (corridorSpacing (sourceDesign p I.plan.g o I.plan.H m) I.plan.H) v π e ω ∂I.Q F ≤
      corridorMeanBudget hPF hp hMoment hμ I.plan.H I.plan.Cnet m I.f
        (sourceDesign p I.plan.g o I.plan.H m) := by
  have h : F {Strict.weightEssInf F} < (1/2 : ℝ≥0∞) ∧ 66 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet :=
    ⟨hAtom, hH, hC⟩
  have hspec := (Classical.choose_spec (corridor_terms_mean hPF hp hMoment hAtom hμ I.plan.H
    I.plan.Cnet hH hC m)).2 S I rfl rfl hRun hdiv hfine o hm v t π e
  unfold corridorMeanBudget corridorMeanConstant
  rw [dite_eq_left h]
  exact hspec

/-- **The chosen endpoint budget bounds the signed endpoint mean** (the conclusion of the
endpoint mean bound at the chosen constant). -/
theorem endpointMeanBudget_spec
    (hAtom : F {Strict.weightEssInf F} < (1 / 2 : ℝ≥0∞)) {S : Schedule μ} (I : Run P p S)
    (hH : 66 ≤ I.plan.H) (hC : (100 : ℝ) ≤ I.plan.Cnet)
    (hRun : 2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧ PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ ((I.n : ℕ) : ℝ))
    (o : Fin 2) (m : ℕ) (hm : 4 ≤ m)
    (v : Fin 2 → Fin (corridorSpacing (sourceDesign p I.plan.g o I.plan.H m) I.plan.H : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (L : ℝ) (hL : 1 ≤ L) (x : P4.Plane) :
    ∫ ω, RealizedAccess.endpoint hPF hp hMoment hμ I o
        (corridorSpacing (sourceDesign p I.plan.g o I.plan.H m) I.plan.H) v π L x ω ∂I.Q F ≤
      endpointMeanBudget hPF hp hMoment hμ I.plan.H I.plan.Cnet I.f := by
  have h : F {Strict.weightEssInf F} < (1/2 : ℝ≥0∞) ∧ 66 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet :=
    ⟨hAtom, hH, hC⟩
  have hspec := (Classical.choose_spec (corridor_endpoint_signed_mean hPF hp hMoment hAtom hμ
    I.plan.H I.plan.Cnet hH hC)).2 S I rfl rfl hRun hdiv hfine o m hm v π L hL x
  unfold endpointMeanBudget
  rw [dite_eq_left h]
  exact hspec

end AhlbergHoffman.Strict.R415.Closure
