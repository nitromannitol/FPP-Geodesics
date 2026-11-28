/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Numeric.ChoiceExistence

public import AhlbergHoffman.Strict.R415.Closure.Defs.Choices
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.Tail
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.FrameClauses
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.FrameRates

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.1 of the ordered numeric witness. -/
theorem numeric_85 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (_r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (_o : Fin (2 : ℕ)), (0 : ℝ) ≤ AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ))) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact (Proofs.NumericClauses3.extractionChi_pos (Proofs.NumericClauses3.one_lt_min_two hp)).le

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1 of the ordered numeric witness. -/
theorem numeric_86 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (_r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (_o : Fin (2 : ℕ)), AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)) < (1 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.extractionChi_lt_one (Proofs.NumericClauses3.one_lt_min_two hp)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_87 :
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
      ((↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).lengthPower : ℝ) +
            (1 : ℝ)) *
          AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)) <
        (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).lengthPower : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  rw [Proofs.NumericClauses3.plan_lengthPower hPF hp hMoment hμ f r]
  exact Proofs.NumericClauses3.sourcePower_mul_lt hp

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_88 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (_r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (_o : Fin (2 : ℕ)),
      (0 : ℝ) ≤ AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ))) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact zero_le_one.trans (Recipes.Extraction.one_le_lengthConstant P F μ (min p 2))

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_89 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).K) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  rw [Proofs.NumericClauses3.fine_K hPF hp hMoment hμ f r o]
  positivity

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_90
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
      (o : Fin (2 : ℕ)), (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).c₁) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact (Proofs.NumericClauses3.margin_pos hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r o)).1

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_91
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
  exact Proofs.NumericClauses3.fine_θh_pos hPF hp hMoment hμ f r o
    (Proofs.NumericClauses3.margin_pos hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r o)).2

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_92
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
      (o : Fin (2 : ℕ)), (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).lam) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  have hm := Proofs.NumericClauses3.margin_pos hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r o)
  exact Proofs.NumericClauses3.fine_lam_nonneg hPF hp hMoment hμ f r o hm.1
    (Proofs.NumericClauses3.fine_θh_pos hPF hp hMoment hμ f r o hm.2)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_93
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
      (o : Fin (2 : ℕ)),
      (6 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).lam <
        Min.min (((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).c₁ / (2 : ℝ)) (1 : ℝ) *
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).θh) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  have hm := Proofs.NumericClauses3.margin_pos hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r o)
  exact Proofs.NumericClauses3.six_lam_lt hPF hp hMoment hμ f r o hm.1
    (Proofs.NumericClauses3.fine_θh_pos hPF hp hMoment hμ f r o hm.2)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_94 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).B) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.fine_B_nonneg hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_95 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)) (S : ℝ),
      (0 : ℝ) ≤ S →
        |((↑μ : Seminorm ℝ AhlbergHoffman.Plane) : AhlbergHoffman.Plane → ℝ)
                (AhlbergHoffman.toPlane
                  (AhlbergHoffman.Strict.R415.Geometry.nearestVertex
                    (S • AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o))) -
              (f.h : AhlbergHoffman.Plane → ℝ)
                (AhlbergHoffman.toPlane
                  (AhlbergHoffman.Strict.R415.Geometry.nearestVertex
                    (S • AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o)))| ≤
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).B) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o S hS
  exact Proofs.NumericClauses3.nearestVertex_gap_le_B hPF hp hMoment hμ f r o hS

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_96 :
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
  exact Proofs.NumericClauses3.fine_ϱ_pos hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_97 :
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
  exact Proofs.NumericClauses3.fine_σ_pos hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_98 :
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
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).σ / (2 : ℝ) <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).bb) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.fine_bb_gt hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_99 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).cμ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.fine_cμ_pos hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_100 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).εy) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.fine_εy_nonneg hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_101 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).εf) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.fine_εf_nonneg hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_102
    (hChoice : closure_statement% @source_extreme_modulus_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).dmod) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  rw [Proofs.NumericClauses3.fine_dmod]
  exact (Classical.epsilon_spec (hChoice hPF hp hMoment hμ f r o)).1

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_103 :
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

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_104 :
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

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_105 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).ε) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact (Proofs.NumericClauses3.fine_ε_pos hPF hp hMoment hμ f r o).le

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_106 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).ρs) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.fine_ρs_nonneg hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_107 :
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
      (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).e) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.plan_e_pos hPF hp hMoment hμ f r

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_108 :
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
      (0 : ℝ) ≤ (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g.s : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Rat.cast_nonneg.2 ((sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g.s_pos.le

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_109 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).H) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.shape_H_nonneg hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_110 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).c) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.shape_c_nonneg hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_111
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
      (0 : ℝ) <
        (AhlbergHoffman.Strict.R415.Integrator.orientedFrame
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
            AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
          (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o) (0 : Fin (2 : ℕ))) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact lt_of_lt_of_le (by norm_num) (Proofs.NumericClauses3.end_bounds hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)).1

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_112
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
      AhlbergHoffman.Strict.R415.Recipes.Extraction.variationRate
          (AhlbergHoffman.Strict.R415.Integrator.orientedFrame
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o)
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).σ
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).bb
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).εy
          (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g.s : ℝ)
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).cμ
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).εf <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).V') := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.variationRate_lt hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_113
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
      AhlbergHoffman.Strict.R415.Recipes.Extraction.variationRate
            (AhlbergHoffman.Strict.R415.Integrator.orientedFrame
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o)
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).σ
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).bb
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).εy
            (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g.s : ℝ)
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).cμ
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).εf +
          (3 : ℝ) *
            AhlbergHoffman.Strict.R415.Recipes.Extraction.badFineRate
              (AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o)
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).εf
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).cμ
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).ϱ <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).A') := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.variation_badFine_lt hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_114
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
      AhlbergHoffman.Strict.R415.Recipes.Extraction.rowSizeRate
          (AhlbergHoffman.Strict.R415.Integrator.orientedFrame
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o)
          (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g.s : ℝ)
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).σ
          (AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ)))
          (AhlbergHoffman.Strict.planeL1 (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o)) <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).R') := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.rowSizeRate_lt hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_115 :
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
      ((1 : ℝ) +
            (↑(⌈(2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).K⌉₊ +
                  (1 : ℕ)) :
              ℝ)) *
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).A' <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).a₀) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.A'_mul_le_a₀ hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_116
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
      ((1 : ℝ) + (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).q : ℝ)) *
            (↑(⌈(2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).K⌉₊ +
                  (1 : ℕ)) :
              ℝ) *
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).A' <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).η *
          (AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
              AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
            (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o) (0 : Fin (2 : ℕ))) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.qA'_lt_ηφ hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_117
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
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).V' <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).δ *
          (AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
              AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
            (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o) (0 : Fin (2 : ℕ))) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.V'_lt_δφ hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_118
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
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).c +
          ((1 : ℝ) + (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).q : ℝ)) *
              (↑(⌈(2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).K⌉₊ +
                    (1 : ℕ)) :
                ℝ) *
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).A' <
        (AhlbergHoffman.Strict.R415.Integrator.orientedFrame
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
            AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
          (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o) (0 : Fin (2 : ℕ))) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.c_add_qA'_lt_φ hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_119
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
      AhlbergHoffman.Strict.R415.Recipes.Extraction.eCoord
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).E (0 : Fin (2 : ℕ))
          ((AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
              AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
            (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o)) <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).c) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.eCoord_zero_lt_c hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_120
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
      AhlbergHoffman.Strict.R415.Recipes.Extraction.eCoord
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).E (1 : Fin (2 : ℕ))
          ((AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
              AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
            (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o)) <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).δ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.eCoord_one_lt_δ hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_121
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
      AhlbergHoffman.Strict.R415.Recipes.Extraction.matAbsSum
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).E *
          (AhlbergHoffman.Strict.R415.Recipes.Extraction.eCoord
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).E (0 : Fin (2 : ℕ))
                ((AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
                    AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
                  (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o)) +
              AhlbergHoffman.Strict.R415.Recipes.Extraction.eCoord
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).E (1 : Fin (2 : ℕ))
                ((AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
                    AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
                  (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o)) +
            (4 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).H *
              (AhlbergHoffman.Strict.R415.Geometry.frameStepBound
                    (AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o) *
                  (AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ)) *
                    (AhlbergHoffman.Strict.planeL1 (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o) +
                      (1 : ℝ))) /
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).K)) <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).c) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.thin_box_lt hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_122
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
      (AhlbergHoffman.Strict.R415.Integrator.orientedFrame
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
            AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
          (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o) (0 : Fin (2 : ℕ)) <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).C) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.φ_lt_C hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_123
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
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).ε *
          (AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
              AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
            (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o) (0 : Fin (2 : ℕ)) <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).e) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.εφ_lt_e hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_124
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
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).ε *
          (AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
              AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
            (AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o) (0 : Fin (2 : ℕ)) <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).C *
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).ν) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.εφ_lt_Cν hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_125 :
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
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).H <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).K / (10 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.fine_H_lt hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_126 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)) (x : AhlbergHoffman.Plane),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).K / (2 : ℝ) /
            ‖(↑(AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o) :
                AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖ ≤
          ‖x‖ →
        ‖x‖ ≤
            ‖(↑(AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g
                        o).symm :
                  (Fin (2 : ℕ) → ℝ) →L[ℝ] AhlbergHoffman.Plane)‖ *
              ((2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).K) →
          x ∉ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).Ub →
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).c₁ ≤
              ((↑μ : Seminorm ℝ AhlbergHoffman.Plane) : AhlbergHoffman.Plane → ℝ) x - (f.h : AhlbergHoffman.Plane → ℝ) x) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o x h1 h2 h3
  exact Proofs.NumericClauses3.gap_of_not_mem_Ub hPF hp hMoment hμ f r o x h1 h2 h3

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_127 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (1 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).C₀) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.one_le_fine_C₀ hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_128 :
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
      (4 : ℝ) *
            ‖(↑(AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o).symm :
                (Fin (2 : ℕ) → ℝ) →L[ℝ] AhlbergHoffman.Plane)‖ *
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).K ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).C₀) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses3.fine_C₀_ge hPF hp hMoment hμ f r o

end AhlbergHoffman.Strict.R415.Closure
