/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Numeric.ChoiceExistence

public import AhlbergHoffman.Strict.R415.Closure.Defs.Choices
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses5.Budgets

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2 of the ordered numeric witness. -/
theorem numeric_169
    (hChoice : closure_statement% @source_frame_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)) (κ : AhlbergHoffman.Strict.R415.Recipes.Access.AccessConstants),
      (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).access f r o = Option.some κ →
        ∀ (hAtom : (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal)),
          AhlbergHoffman.Strict.R415.Recipes.Access.cutTailConstant
              (AhlbergHoffman.Strict.R415.Closure.sourceDesign p
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r))
              (AhlbergHoffman.Strict.R415.Closure.objectiveBudget hPF hp hMoment hμ hAtom
                (AhlbergHoffman.Strict.R415.Closure.sourceDesign p
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r))) ≤
            κ.A) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ hAtom
  obtain rfl := Proofs.NumericClauses4.access_inv hPF hp hMoment hμ f r o hκ
  rw [Proofs.NumericClauses4.plan_H hPF hp hMoment hμ f r,
    Proofs.NumericClauses4.candidates_eq hPF hp hMoment hμ f r]
  exact Proofs.NumericClauses5.cutTail_le_A hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r) hAtom

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_170 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (_r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      AhlbergHoffman.Strict.R415.Closure.baselineBudget hPF hp hMoment hμ f (66 : ℕ) (100 : ℝ) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).C₀) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact Proofs.NumericClauses5.baseline_le_C₀ hPF hp hMoment hμ f

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_171 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (_r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (AhlbergHoffman.Strict.R415.Closure.primaryBudgets hPF hp hMoment hμ).1 f (66 : ℕ) (100 : ℝ) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).C₁) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact Proofs.NumericClauses5.primary1_le_C₁ hPF hp hMoment hμ f

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_172 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (_r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (AhlbergHoffman.Strict.R415.Closure.primaryBudgets hPF hp hMoment hμ).2.1 f (66 : ℕ) (100 : ℝ) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).C₀) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact Proofs.NumericClauses5.primary2_le_C₀ hPF hp hMoment hμ f

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_173 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (_r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (AhlbergHoffman.Strict.R415.Closure.replacementBudgets hPF hp hMoment hμ).2 f (66 : ℕ) (100 : ℝ) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).CV) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact Proofs.NumericClauses5.replacement_le_CV hPF hp hMoment hμ f

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_174 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (_r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (AhlbergHoffman.Strict.R415.Closure.outputBudgets hPF hp hMoment hμ).1 f (66 : ℕ) (100 : ℝ) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).CTr) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact Proofs.NumericClauses5.output1_le_CTr hPF hp hMoment hμ f

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_175 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (_r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (AhlbergHoffman.Strict.R415.Closure.outputBudgets hPF hp hMoment hμ).2 (66 : ℕ)
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).radius f) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).ROut) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact Proofs.NumericClauses5.output2_le_ROut hPF hp hMoment hμ f

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_176 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (↑(↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).links : ℕ) : ℝ) *
            (AhlbergHoffman.Strict.R415.Closure.phasedNegativeConstant 66) +
          (2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).C₀ ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).A) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact Proofs.NumericClauses5.links_le_A hPF hp hMoment hμ f r

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_177 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).δ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact Proofs.NumericClauses5.plan_δ_pos hPF hp hMoment hμ f r

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_178 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).ζ + (AhlbergHoffman.Strict.R415.Closure.phasedNegativeConstant 66) ≤
        (AhlbergHoffman.Strict.R415.Closure.phasedNegativeConstant 66+1)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact Proofs.NumericClauses5.ζ_add_le hPF hp hMoment hμ f r

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_179 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (62 : ℝ) *
            ((248 : ℝ) * (AhlbergHoffman.Strict.R415.Closure.phasedNegativeConstant 66+1) /
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).δ) +
          (4 : ℝ) *
              Max.max ((AhlbergHoffman.Strict.R415.Closure.primaryBudgets hPF hp hMoment hμ).2.2.1 f (66 : ℕ) (100 : ℝ))
                (1 : ℝ) /
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).δ ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).Kδ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact Proofs.NumericClauses5.Kδ_ge_left hPF hp hMoment hμ f r

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_180 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (4 : ℝ) *
            Max.max ((AhlbergHoffman.Strict.R415.Closure.primaryBudgets hPF hp hMoment hμ).2.2.2 f (66 : ℕ) (100 : ℝ))
              (1 : ℝ) /
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).δ ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).Kδ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact Proofs.NumericClauses5.Kδ_ge_right hPF hp hMoment hμ f r

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_181 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (248 : ℝ) * (AhlbergHoffman.Strict.R415.Closure.phasedNegativeConstant 66+1) /
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).δ ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).M₀) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact Proofs.NumericClauses5.M₀_ge hPF hp hMoment hμ f r

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_182 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (_r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (10 : ℝ) * ((↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).radius f) : ℝ) + (1 : ℝ)) +
          (1 : ℝ) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).Hstar) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact le_of_eq (Proofs.NumericClauses5.constants_Hstar' hPF hp hMoment hμ f).symm

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_183 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (_r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (4 : ℝ) * ((↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).radius f) : ℝ) + (1 : ℝ)) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).Gstar) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact le_of_eq (Proofs.NumericClauses5.constants_Gstar hPF hp hMoment hμ f).symm

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_184 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (_r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (8 : ℝ) * ((↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).radius f) : ℝ) + (1 : ℝ)) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).Lstar) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact le_of_eq (Proofs.NumericClauses5.constants_Lstar hPF hp hMoment hμ f).symm

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 of the ordered numeric witness. -/
theorem numeric_185 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).Kδ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact Proofs.NumericClauses5.Kδ_nonneg hPF hp hMoment hμ f r

end AhlbergHoffman.Strict.R415.Closure
