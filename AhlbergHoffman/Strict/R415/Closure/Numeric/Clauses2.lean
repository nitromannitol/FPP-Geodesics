/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Numeric.ChoiceExistence

public import AhlbergHoffman.Strict.R415.Closure.Defs.Choices
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses2.ThresholdRun
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses2.WitnessFacts
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.Cascade

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_47
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      AhlbergHoffman.Strict.R415.Recipes.Extraction.rowVariationBound
            (AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o)
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).σ
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).bb
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).εy
            (AhlbergHoffman.Strict.R415.Recipes.Extraction.fineLengthBound
              (AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ))
              (‖I.f.h‖ + ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).B +
                AhlbergHoffman.Strict.latticeL1
                    (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)) ^
                  AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)))
              (AhlbergHoffman.Strict.R415.Recipes.Extraction.fineSlack μ
                (AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o) (↑(↑I.n : ℕ) : ℝ)
                (AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ))))
              (AhlbergHoffman.Strict.R415.Recipes.Extraction.fineCountBound
                (AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o) (↑(↑I.n : ℕ) : ℝ)
                (AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ)))
                (AhlbergHoffman.Strict.latticeL1
                  (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)))
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).ϱ)
              (↑(↑I.n : ℕ) : ℝ))
            (↑I.plan.g.s : ℝ)
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).cμ
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).εf
            (AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ)) +
          (3 : ℝ) *
            AhlbergHoffman.Strict.R415.Recipes.Extraction.badFineBound
              (AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o)
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).εf
              (AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ))
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).cμ
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).ϱ ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).A' *
          AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_48
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      AhlbergHoffman.Strict.R415.Recipes.Extraction.rowVariationBound
          (AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o)
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).σ
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).bb
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).εy
          (AhlbergHoffman.Strict.R415.Recipes.Extraction.fineLengthBound
            (AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ))
            (‖I.f.h‖ + ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).B +
              AhlbergHoffman.Strict.latticeL1
                  (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)) ^
                AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)))
            (AhlbergHoffman.Strict.R415.Recipes.Extraction.fineSlack μ
              (AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o) (↑(↑I.n : ℕ) : ℝ)
              (AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ))))
            (AhlbergHoffman.Strict.R415.Recipes.Extraction.fineCountBound
              (AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o) (↑(↑I.n : ℕ) : ℝ)
              (AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ)))
              (AhlbergHoffman.Strict.latticeL1
                (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)))
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).ϱ)
            (↑(↑I.n : ℕ) : ℝ))
          (↑I.plan.g.s : ℝ) ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).cμ
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).εf
          (AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ)) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).V' *
          AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_49
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      AhlbergHoffman.Strict.R415.Recipes.Extraction.rowSizeBound
          (AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o) (↑I.plan.g.s : ℝ)
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).σ
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).bb (↑(↑I.n : ℕ) : ℝ)
          (AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ)))
          (AhlbergHoffman.Strict.latticeL1 (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ))) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).R' *
          AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_50
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      (0 : ℤ) ≤
        ⌊(AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o : AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
              (((1 : ℝ) / (↑(↑I.n : ℕ) : ℝ)) •
                AhlbergHoffman.toPlane (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)))
              (0 : Fin (2 : ℕ)) +
            (1 / 2 : ℝ)⌋) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_51
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      (3 : ℝ) *
                AhlbergHoffman.Strict.R415.Recipes.Extraction.badBudget μ
                  (AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o) (↑(↑I.n : ℕ) : ℝ)
                  (AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)))
                  (AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ)))
                  (AhlbergHoffman.Strict.latticeL1
                    (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)))
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).B
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).K
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).c₁ /
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).θh +
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).A' *
              AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ) +
          (↑(⌈(2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).K⌉₊ +
                  (1 : ℕ)) :
              ℝ) *
            ((2 : ℝ) +
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).A' *
                  AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ) +
              (3 : ℝ) *
                  AhlbergHoffman.Strict.R415.Recipes.Extraction.badBudget μ
                    (AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o) (↑(↑I.n : ℕ) : ℝ)
                    (AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)))
                    (AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ)))
                    (AhlbergHoffman.Strict.latticeL1
                      (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)))
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).B
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).K
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).c₁ /
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).θh) ≤
        I.plan.a₀ * AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_52
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      ((1 : ℝ) + (↑I.plan.q : ℝ)) *
            (↑(⌈(2 : ℝ) *
                      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).K⌉₊ +
                  (1 : ℕ)) :
              ℝ) *
          ((2 : ℝ) +
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).A' *
                AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ) +
            (3 : ℝ) *
                AhlbergHoffman.Strict.R415.Recipes.Extraction.badBudget μ
                  (AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o) (↑(↑I.n : ℕ) : ℝ)
                  (AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)))
                  (AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ)))
                  (AhlbergHoffman.Strict.latticeL1
                    (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)))
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).B
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).K
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).c₁ /
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).θh) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).η *
          (↑(AhlbergHoffman.Strict.R415.Closure.sourceColumns I.plan o (↑I.n : ℕ)) : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_53
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).V' *
          AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).δ *
          (↑(AhlbergHoffman.Strict.R415.Closure.sourceColumns I.plan o (↑I.n : ℕ)) : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_54
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).R' *
          AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ) ≤
        (↑(AhlbergHoffman.Strict.R415.Closure.sourceColumns I.plan o (↑I.n : ℕ)) : ℝ) ^ (2 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_55
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      I.plan.c * AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ) ≤
        (↑(AhlbergHoffman.Strict.R415.Closure.sourceColumns I.plan o (↑I.n : ℕ)) : ℝ) -
          ((1 : ℝ) + (↑I.plan.q : ℝ)) *
              (↑(⌈(2 : ℝ) *
                        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).K⌉₊ +
                    (1 : ℕ)) :
                ℝ) *
            ((2 : ℝ) +
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).A' *
                  AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ) +
              (3 : ℝ) *
                  AhlbergHoffman.Strict.R415.Recipes.Extraction.badBudget μ
                    (AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o) (↑(↑I.n : ℕ) : ℝ)
                    (AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)))
                    (AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ)))
                    (AhlbergHoffman.Strict.latticeL1
                      (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)))
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).B
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).K
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).c₁ /
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).θh)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_56
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).ε *
          (↑(AhlbergHoffman.Strict.R415.Closure.sourceColumns I.plan o (↑I.n : ℕ)) : ℝ) ≤
        I.plan.e * AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_57
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      (↑(AhlbergHoffman.Strict.R415.Closure.sourceColumns I.plan o (↑I.n : ℕ)) : ℝ) ≤
        I.plan.C * AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_58
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).ε *
          (↑(AhlbergHoffman.Strict.R415.Closure.sourceColumns I.plan o (↑I.n : ℕ)) : ℝ) ≤
        I.plan.C * AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ) * I.plan.ν) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_59
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).N₀ ≤
        AhlbergHoffman.Strict.R415.Closure.sourceColumns I.plan o (↑I.n : ℕ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_60
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).K ≤
        ‖(AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o : AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
            (((1 : ℝ) / (↑(↑I.n : ℕ) : ℝ)) •
              AhlbergHoffman.toPlane (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)))‖) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_61
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      AhlbergHoffman.Strict.R415.Recipes.Extraction.eCoord
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape I.f I.request o).E
            (0 : Fin (2 : ℕ))
            ((AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o : AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
              (((1 : ℝ) / (↑(↑I.n : ℕ) : ℝ)) •
                AhlbergHoffman.toPlane (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)))) +
          AhlbergHoffman.Strict.R415.Recipes.Extraction.matAbsSum
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape I.f I.request o).E⁻¹ *
            ((2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).K +
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).ρs) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape I.f I.request o).c *
            AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ) +
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape I.f I.request o).H) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_62
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      AhlbergHoffman.Strict.R415.Recipes.Extraction.eCoord
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape I.f I.request o).E
            (1 : Fin (2 : ℕ))
            ((AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o : AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
              (((1 : ℝ) / (↑(↑I.n : ℕ) : ℝ)) •
                AhlbergHoffman.toPlane (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)))) +
          AhlbergHoffman.Strict.R415.Recipes.Extraction.matAbsSum
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape I.f I.request o).E⁻¹ *
            ((2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).K +
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).ρs) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape I.f I.request o).δ *
            AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ) +
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape I.f I.request o).H) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 of the ordered numeric witness. -/
theorem numeric_63
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule)
      (o : Fin (2 : ℕ)),
      AhlbergHoffman.Strict.R415.Recipes.Extraction.matAbsSum
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape I.f I.request o).E *
          (AhlbergHoffman.Strict.R415.Recipes.Extraction.eCoord
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape I.f I.request o).E
                  (0 : Fin (2 : ℕ))
                  ((AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o :
                      AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
                    (((1 : ℝ) / (↑(↑I.n : ℕ) : ℝ)) •
                      AhlbergHoffman.toPlane
                        (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)))) +
                AhlbergHoffman.Strict.R415.Recipes.Extraction.eCoord
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape I.f I.request o).E
                  (1 : Fin (2 : ℕ))
                  ((AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o :
                      AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
                    (((1 : ℝ) / (↑(↑I.n : ℕ) : ℝ)) •
                      AhlbergHoffman.toPlane
                        (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)))) +
              (2 : ℝ) *
                  AhlbergHoffman.Strict.R415.Recipes.Extraction.matAbsSum
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape I.f I.request o).E⁻¹ *
                ((2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).K +
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).ρs) +
            (4 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape I.f I.request o).H *
              (AhlbergHoffman.Strict.R415.Geometry.frameStepBound
                    (AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o) *
                  (AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ)) *
                    AhlbergHoffman.Strict.latticeL1
                      (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ))) /
                ((↑(↑I.n : ℕ) : ℝ) *
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).K))) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape I.f I.request o).c *
          (↑((↑I.n : ℕ) ^ I.plan.lengthPower + (1 : ℕ)) : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ
    (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Clause OrderedNumeric.2.2.2.2.2.2.1.1 of the ordered numeric witness. -/
theorem numeric_64 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (4 : ℕ) ≤ (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact le_max_left _ _

/-- Clause OrderedNumeric.2.2.2.2.2.2.1.2 of the ordered numeric witness. -/
theorem numeric_65 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (2 : ℝ) *
            (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).lengthPower : ℝ) +
          (10 : ℝ) <
        (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r) : ℝ) *
          ((1 : ℝ) - AhlbergHoffman.Strict.R415.Closure.gaugeExponent p)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  have hγ := Proofs.NumericClauses2.gaugeExponent_lt_one hp
  have hpos : 0 < 1 - gaugeExponent p := by linarith
  show 2 * ((sourcePower p : ℕ) : ℝ) + 10 < ((sourceCandidates p : ℕ) : ℝ) * (1 - gaugeExponent p)
  have h1 : (2 * (sourcePower p : ℝ) + 11) / (1 - gaugeExponent p) ≤
      (⌈(2 * (sourcePower p : ℝ) + 11) / (1 - gaugeExponent p)⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ((⌈(2 * (sourcePower p : ℝ) + 11) / (1 - gaugeExponent p)⌉₊ + 1 : ℕ) : ℝ) ≤
      (sourceCandidates p : ℝ) := by
    unfold sourceCandidates
    exact_mod_cast le_max_right _ _
  push_cast at h2
  rw [div_le_iff₀ hpos] at h1
  nlinarith [mul_le_mul_of_nonneg_right h2 hpos.le]

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.1.1 of the ordered numeric witness. -/
theorem numeric_66 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ),
      (64 : ℕ) ≤ (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).radius f) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f
  exact le_max_left _ _

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.1.2 of the ordered numeric witness. -/
theorem numeric_67 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ),
      (64 : ℝ) + (2 : ℝ) * (AhlbergHoffman.Strict.R415.Closure.replacementBudgets hPF hp hMoment hμ).1 (66 : ℕ) <
        (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).radius f) : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f
  show (64 : ℝ) + 2 * (replacementBudgets hPF hp hMoment hμ).1 (66 : ℕ) <
    ((sourceRadius hPF hp hMoment hμ : ℕ) : ℝ)
  have h1 : (66 + 2 * (replacementBudgets hPF hp hMoment hμ).1 (66 : ℕ) : ℝ) ≤
      (⌈66 + 2 * (replacementBudgets hPF hp hMoment hμ).1 (66 : ℕ)⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ((⌈66 + 2 * (replacementBudgets hPF hp hMoment hμ).1 (66 : ℕ)⌉₊ + 1 : ℕ) : ℝ) ≤
      (sourceRadius hPF hp hMoment hμ : ℝ) := by
    unfold sourceRadius
    exact_mod_cast le_max_right _ _
  push_cast at h2
  linarith

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.1.1 of the ordered numeric witness. -/
theorem numeric_68 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).K =
        (100 : ℝ) *
          ((↑(AhlbergHoffman.Strict.R415.Closure.candidateRadius (66 : ℕ)
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r)) :
              ℝ) +
            (1 : ℝ))) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  rfl

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.1.2.1 of the ordered numeric witness. -/
theorem numeric_69 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).H =
        (↑(AhlbergHoffman.Strict.R415.Closure.candidateRadius (66 : ℕ)
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r)) :
            ℝ) /
          (2 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  rfl

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.1.2.2.1 of the ordered numeric witness. -/
theorem numeric_70 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).ϱ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact lt_min (div_pos (Rat.cast_pos.mpr r.hs) (by norm_num))
    (div_pos (one_div_pos.mpr (Nat.cast_pos.mpr (PNat.pos _))) (by norm_num))

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.1.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_71 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)),
      (12 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).ϱ <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).H) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  have hρ : ((sourceOrderedData hPF hp hMoment hμ).fine f r o).ϱ ≤ 1 / 1000 := by
    refine (min_le_right _ _).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact div_le_one_of_le₀ (by exact_mod_cast (one_le : (1 : ℕ+) ≤ _)) (Nat.cast_nonneg _)
  have hH : (200 : ℝ) ≤ ((sourceOrderedData hPF hp hMoment hμ).fine f r o).H := by
    show (200 : ℝ) ≤ (candidateRadius 66 (sourceCandidates p) : ℝ) / 2
    have h1 := Proofs.NumericClauses2.candidateRadius_ge 66 (sourceCandidates p)
    have h2 : 4 ≤ sourceCandidates p := le_max_left _ _
    have h3 : (400 : ℝ) ≤ (candidateRadius 66 (sourceCandidates p) : ℝ) := by
      exact_mod_cast (by omega : 400 ≤ candidateRadius 66 (sourceCandidates p))
    linarith
  linarith

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.1.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_72 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).σ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact one_div_pos.mpr (Nat.cast_pos.mpr (PNat.pos _))

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_73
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
      (o : Fin (2 : ℕ)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).bb +
          (2 : ℝ) *
              ((↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g.s : ℝ) +
                (1 : ℝ)) *
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).ϱ ≤
        (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g.s : ℝ) / (50 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  have hg : ((sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g.s = r.s :=
    (Classical.epsilon_spec (hChoice hPF hp hMoment hμ f r)).1
  rw [hg]
  have hs : (0 : ℝ) < r.s := Rat.cast_pos.mpr r.hs
  have hs1 : (r.s : ℝ) < 1 / 10 := lt_of_lt_of_le r.hsη (min_le_right _ _)
  have hbb : ((sourceOrderedData hPF hp hMoment hμ).fine f r o).bb ≤ (r.s : ℝ) / 1280000 :=
    Proofs.NumericClauses2.phaseStep_le r.hs
  have hρ : ((sourceOrderedData hPF hp hMoment hμ).fine f r o).ϱ ≤ (r.s : ℝ) / 100000 :=
    min_le_left _ _
  nlinarith [mul_le_mul_of_nonneg_left hρ (by linarith : (0 : ℝ) ≤ 2 * ((r.s : ℝ) + 1))]

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_74
    (hChoice : closure_statement% @source_cone_margin_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).θh) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  have hm := Classical.epsilon_spec (hChoice hPF hp hMoment hμ f r o)
  exact Proofs.NumericClauses2.theta_pos hm.2.1 (Recipes.Extraction.matAbsSum_nonneg _)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_75 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).θh < (1 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_76
    (hChoice : closure_statement% @source_cone_margin_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).lam) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  have hm := Classical.epsilon_spec (hChoice hPF hp hMoment hμ f r o)
  have hθ : 0 < ((sourceOrderedData hPF hp hMoment hμ).fine f r o).θh :=
    Proofs.NumericClauses2.theta_pos hm.2.1 (Recipes.Extraction.matAbsSum_nonneg _)
  exact div_pos (mul_pos (lt_min (half_pos hm.1) one_pos) hθ) (by norm_num)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_77 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).δ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.fine_δ_pos hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_78 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).η) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.fine_η_pos hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2 of the ordered numeric witness. -/
theorem numeric_79 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).ε) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  have hH : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Hstar := by
    show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
    positivity
  exact lt_min (div_pos (Proofs.NumericClauses2.e_pos (Proofs.NumericClauses2.zeta_pos r.hε hH) (Nat.cast_nonneg _)) (by norm_num))
    (div_pos (Proofs.NumericClauses2.nu_pos (Proofs.NumericClauses2.e_pos
      (Proofs.NumericClauses2.zeta_pos r.hε hH) (Nat.cast_nonneg _))) (by norm_num))

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_80 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).σ =
        (1 : ℝ) /
          (↑(↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).phaseSize : ℕ) : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  rfl

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.1.1 of the ordered numeric witness. -/
theorem numeric_81 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).δ =
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r (0 : Fin (2 : ℕ))).δ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  rfl

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.1.2.1 of the ordered numeric witness. -/
theorem numeric_82 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).η =
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r (0 : Fin (2 : ℕ))).η) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  rfl

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.1.2.2 of the ordered numeric witness. -/
theorem numeric_83 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).ε =
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r (0 : Fin (2 : ℕ))).ε) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  rfl

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.1 of the ordered numeric witness. -/
theorem numeric_84 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (_o : Fin (2 : ℕ)),
      (2 : ℕ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).lengthPower) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Nat.le_add_left 2 _

end AhlbergHoffman.Strict.R415.Closure
