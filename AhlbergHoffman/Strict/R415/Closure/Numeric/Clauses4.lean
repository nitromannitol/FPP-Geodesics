/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Numeric.ChoiceExistence

public import AhlbergHoffman.Strict.R415.Closure.Defs.Choices
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4.Access
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses5.Slab

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_129 :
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
      (2 : ℝ) *
            ‖(↑(AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o).symm :
                (Fin (2 : ℕ) → ℝ) →L[ℝ] AhlbergHoffman.Plane)‖ *
          (((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).ϱ +
            (2 : ℝ) *
              AhlbergHoffman.Strict.R415.Geometry.frameStepBound
                (AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o)) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).C₀) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses4.C₀_ge_ϱ_step hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_130 :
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
      ⌈(2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).K⌉₊ + (1 : ℕ) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).q) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses4.ceil_add_one_le_q hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_131 :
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
  exact Proofs.NumericClauses4.fine_θh_lt_one hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_132 :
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
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).K / (2 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses4.twelve_ϱ_lt hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_133 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (2 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).K) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact (by norm_num : (2:ℝ) ≤ 100).trans (Proofs.NumericClauses4.fine_K_ge hPF hp hMoment hμ f r o)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_134 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).κ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  rw [Proofs.NumericClauses4.fine_κ]
  norm_num

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_135 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).κ ≤ (1 / 2 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  rw [Proofs.NumericClauses4.fine_κ]
  norm_num

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 of the ordered numeric witness. -/
theorem numeric_136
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
      ∀ x ∈ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).Uf,
        (0 : ℝ) ≤
          (AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
              AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
            x (0 : Fin (2 : ℕ))) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o x hx
  exact (Proofs.NumericClauses4.Uf_cone hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r) x hx).1

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 of the ordered numeric witness. -/
theorem numeric_137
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
      ∀ x ∈ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).Uf,
        |(AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
                AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
              x (1 : Fin (2 : ℕ))| ≤
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).κ *
            (AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
                AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
              x (0 : Fin (2 : ℕ))) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o x hx
  exact (Proofs.NumericClauses4.Uf_cone hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r) x hx).2

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_138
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
      ∀ x ∈ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).Uf,
        |AhlbergHoffman.Strict.R415.Recipes.Extraction.transverse
              (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g.s : ℝ)
              ((AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
                  AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
                x)| ≤
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).εy *
            ((↑μ : Seminorm ℝ AhlbergHoffman.Plane) : AhlbergHoffman.Plane → ℝ) x) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o x hx
  exact Proofs.NumericClauses4.Uf_transverse hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r) x hx

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. The existence of the modulus is `source_extreme_modulus_exists`. -/
theorem numeric_139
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
      (o : Fin (2 : ℕ)) {ι : Type} (s T : Finset ι) (z : ι → AhlbergHoffman.Plane) (t : ι → ℝ) (n N e excess : ℝ),
      (0 : ℝ) < n →
        (0 : ℝ) < N →
          T ⊆ s →
            (∀ i ∈ T,
                (((↑μ : Seminorm ℝ AhlbergHoffman.Plane) : AhlbergHoffman.Plane → ℝ) (z i))⁻¹ • z i ∉
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).Uf) →
              ‖∑ i ∈ s, z i - N • AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd f o‖ ≤
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).dmod * N →
                ((1 : ℝ) - ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).dmod) * N ≤
                    ((↑μ : Seminorm ℝ AhlbergHoffman.Plane) : AhlbergHoffman.Plane → ℝ) (∑ i ∈ s, z i) →
                  (∀ i ∈ s, n * ((↑μ : Seminorm ℝ AhlbergHoffman.Plane) : AhlbergHoffman.Plane → ℝ) (z i) - e ≤ t i) →
                    ∑ i ∈ s, t i ≤ n * N + excess →
                      (excess + e * (↑s.card : ℝ)) / n ≤
                          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).dmod * N →
                        ∑ i ∈ T, ((↑μ : Seminorm ℝ AhlbergHoffman.Plane) : AhlbergHoffman.Plane → ℝ) (z i) ≤
                          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).εf * N) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact (Classical.epsilon_spec (hChoice hPF hp hMoment hμ f r o)).2.2

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_140 :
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
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).cμ * ‖x‖ ≤
        ((↑μ : Seminorm ℝ AhlbergHoffman.Plane) : AhlbergHoffman.Plane → ℝ) x) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o x
  rw [Proofs.NumericClauses3.fine_cμ]
  exact Proofs.NumericClauses3.cμ_spec.2 x

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_141 :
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
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).E *
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).E⁻¹ =
        (1 : AhlbergHoffman.Strict.R415.P4.PlaneMatrix)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses4.shape_E_mul_inv hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_142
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
      (o : Fin (2 : ℕ)), (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).κ') := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact (Proofs.NumericClauses3.margin_pos hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r o)).2

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_143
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
      ∀ x ∈ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).Ub,
        ∀ (a : Fin (2 : ℕ)),
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).κ' *
              ‖(AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
                    AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
                  x‖ ≤
            AhlbergHoffman.Strict.R415.Recipes.Extraction.eCoord
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).E a
              ((AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
                  AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
                x)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o x hx a
  exact (Proofs.NumericClauses4.Ub_spec hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r o) x hx).1 a

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_144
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
      ((4 : ℝ) *
              AhlbergHoffman.Strict.R415.Recipes.Extraction.matAbsSum
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).E⁻¹ +
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).κ') *
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).θh ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).κ' / (2 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses4.margin_θh hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r o)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. `ρs = 1 + 2·frameStepBound (orientedFrame g o)` needs the chosen frame's
norm bound, the precision of the final frame; hence the premise. -/
theorem numeric_145
    (_hChoice : closure_statement% @source_frame_exists) :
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
      (2 : ℝ) *
            AhlbergHoffman.Strict.R415.Recipes.Extraction.matAbsSum
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).E⁻¹ *
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).ρs ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).H) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses4.two_inv_ρs_le_H hPF hp hMoment hμ f r o (source_frame_exists hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. `ρs = 1 + 2·frameStepBound (orientedFrame g o)` needs the chosen frame's
norm bound, the precision of the final frame; hence the premise. -/
theorem numeric_146
    (_hChoice : closure_statement% @source_frame_exists) :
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
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).E⁻¹ *
          ((3 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).K +
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).ρs) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).H) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses4.inv_K_ρs_le_H hPF hp hMoment hμ f r o (source_frame_exists hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_147 :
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
      (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).T) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses4.plan_T_nonneg hPF hp hMoment hμ f r

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_148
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
      ∀ x ∈ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).Ub,
        ‖(AhlbergHoffman.Strict.R415.Integrator.orientedFrame
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o :
                  AhlbergHoffman.Plane → Fin (2 : ℕ) → ℝ)
                x‖ /
            (4 : ℝ) ≤
          (f.h : AhlbergHoffman.Plane → ℝ) x) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o x hx
  exact (Proofs.NumericClauses4.Ub_spec hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r o) x hx).2

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_149 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
      (o : Fin (2 : ℕ)), (1 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).ρs) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses4.one_le_ρs hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_150 :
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
      ((8 : ℝ) *
              (|(f.h : AhlbergHoffman.Plane → ℝ)
                    (AhlbergHoffman.Strict.R415.Recipes.Output.outputDirection
                      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o)| +
                |(f.h : AhlbergHoffman.Plane → ℝ)
                    (AhlbergHoffman.Strict.R415.Recipes.Output.outputDirection
                      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g
                      (AhlbergHoffman.Strict.R415.Recipes.Gauges.transverse o))|) +
            (1 : ℝ)) *
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).θh ≤
        (1 / 8 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses4.slope_θh_le hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 of the ordered numeric witness. -/
theorem numeric_151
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
      (4 : ℝ) +
          (64 : ℝ) *
                (|(f.h : AhlbergHoffman.Plane → ℝ)
                      (AhlbergHoffman.Strict.R415.Recipes.Output.outputDirection
                        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o)| +
                  |(f.h : AhlbergHoffman.Plane → ℝ)
                      (AhlbergHoffman.Strict.R415.Recipes.Output.outputDirection
                        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g
                        (AhlbergHoffman.Strict.R415.Recipes.Gauges.transverse o))|) *
              (((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).ρs + (1 : ℝ)) /
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine f r o).K ≤
        (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).m₀ : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact Proofs.NumericClauses4.m₀_bound hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_152 :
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
      ∃ (κ : AhlbergHoffman.Strict.R415.Recipes.Access.AccessConstants),
        (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).access f r o = Option.some κ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o
  exact ⟨_, Proofs.NumericClauses4.access_eq hPF hp hMoment hμ f r o⟩

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.matrix_mem of the ordered numeric witness. -/
theorem numeric_153 :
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
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).E ∈ κ.g.matrices) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  obtain rfl := Proofs.NumericClauses4.access_inv hPF hp hMoment hμ f r o hκ
  exact Proofs.NumericClauses4.shape_E_mem hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.H_le of the ordered numeric witness. -/
theorem numeric_154 :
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
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).H ≤ κ.H) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  obtain rfl := Proofs.NumericClauses4.access_inv hPF hp hMoment hμ f r o hκ
  exact le_rfl

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.c_le of the ordered numeric witness. -/
theorem numeric_155 :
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
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).c ≤ κ.c) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  obtain rfl := Proofs.NumericClauses4.access_inv hPF hp hMoment hμ f r o hκ
  exact le_rfl

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.m₀_le of the ordered numeric witness. -/
theorem numeric_156 :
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
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).m₀ ≤ κ.m₀) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  obtain rfl := Proofs.NumericClauses4.access_inv hPF hp hMoment hμ f r o hκ
  exact le_rfl

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.δ_nonneg of the ordered numeric witness. -/
theorem numeric_157 :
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
        (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).δ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  exact (Proofs.NumericClauses3.shape_δ_pos hPF hp hMoment hμ f r o).le

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.δ_le of the ordered numeric witness. -/
theorem numeric_158 :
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
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).shape f r o).δ ≤
          κ.thinWidth ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).e) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  obtain rfl := Proofs.NumericClauses4.access_inv hPF hp hMoment hμ f r o hκ
  exact le_rfl

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 of the ordered numeric witness. -/
theorem numeric_159 :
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
        κ.threshold ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).e ≤
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).T) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  obtain rfl := Proofs.NumericClauses4.access_inv hPF hp hMoment hμ f r o hκ
  rw [Proofs.NumericClauses4.plan_T]
  exact le_max_right _ _

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1 of the ordered numeric witness. -/
theorem numeric_160 :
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
        (1 : ℕ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).lengthPower) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  rw [Proofs.NumericClauses3.plan_lengthPower]
  unfold sourcePower
  omega

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_161 :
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
        κ.τ =
          (AhlbergHoffman.Strict.R415.Closure.sourceDesign p
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r)).τ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  obtain rfl := Proofs.NumericClauses4.access_inv hPF hp hMoment hμ f r o hκ
  rw [Proofs.NumericClauses4.plan_H hPF hp hMoment hμ f r, Proofs.NumericClauses4.candidates_eq hPF hp hMoment hμ f r]
  exact Proofs.NumericClauses4.accessU_τ_eq hPF hp hMoment hμ f r o

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 of the ordered numeric witness. The envelope window of `sourceDesign` is scaled by `exteriorGeometryFactor`,
which is `1` at the frame (precision of the final frame), where κ is fixed before g; hence the premise. -/
theorem numeric_162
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
        κ.S =
          AhlbergHoffman.Strict.R415.Closure.corridorSpacing
            (AhlbergHoffman.Strict.R415.Closure.sourceDesign p
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r))
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  obtain rfl := Proofs.NumericClauses4.access_inv hPF hp hMoment hμ f r o hκ
  rw [Proofs.NumericClauses4.plan_H hPF hp hMoment hμ f r, Proofs.NumericClauses4.candidates_eq hPF hp hMoment hμ f r, Proofs.NumericClauses4.accessU_S hPF hp hMoment hμ f r, Proofs.NumericClauses4.corridorSpacing_slab p _ o _ _ _
    (Proofs.NumericClauses4.accessU_factor hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r))]

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_163 :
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
      (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).access f r o = Option.some κ → κ.r₀ = (1 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  obtain rfl := Proofs.NumericClauses4.access_inv hPF hp hMoment hμ f r o hκ
  rfl

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 of the ordered numeric witness. The envelope window of `sourceDesign` is scaled by `exteriorGeometryFactor`,
which is `1` at the frame (precision of the final frame), where κ is fixed before g; hence the premise. -/
theorem numeric_164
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
        κ.r =
          Fintype.card
            (Fin
                ((2 : ℕ) *
                    AhlbergHoffman.Strict.R415.Closure.RealizedAccess.testRadius
                      (AhlbergHoffman.Strict.R415.Closure.sourceDesign p
                        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o
                        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
                        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r))
                      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H +
                  (1 : ℕ)) →
              Fin
                (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).phaseSize : ℕ))) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  obtain rfl := Proofs.NumericClauses4.access_inv hPF hp hMoment hμ f r o hκ
  rw [Proofs.NumericClauses4.plan_H hPF hp hMoment hμ f r, Proofs.NumericClauses4.candidates_eq hPF hp hMoment hμ f r]
  exact Proofs.NumericClauses4.accessU_r_eq hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 of the ordered numeric witness. The envelope window of `sourceDesign` is scaled by `exteriorGeometryFactor`,
which is `1` at the frame (precision of the final frame), where κ is fixed before g; hence the premise. -/
theorem numeric_165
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
        κ.r' =
          Fintype.card
            (AhlbergHoffman.Strict.R415.Recipes.Access.CutKeyIndex
                (AhlbergHoffman.Strict.R415.Closure.sourceDesign p
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r))
                (Fin
                  ((2 : ℕ) *
                      (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.envelopeRadius
                            (AhlbergHoffman.Strict.R415.Closure.sourceDesign p
                              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o
                              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
                              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r))
                            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H +
                          (AhlbergHoffman.Strict.R415.Closure.sourceDesign p
                              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o
                              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
                              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f
                                r)).supportRadius +
                        (2 : ℕ)) +
                    (1 : ℕ))) →
              Fin
                (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).phaseSize : ℕ))) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  obtain rfl := Proofs.NumericClauses4.access_inv hPF hp hMoment hμ f r o hκ
  rw [Proofs.NumericClauses4.plan_H hPF hp hMoment hμ f r, Proofs.NumericClauses4.candidates_eq hPF hp hMoment hμ f r]
  exact Proofs.NumericClauses4.accessU_r'_eq hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. The envelope window of `sourceDesign` is scaled by `exteriorGeometryFactor`,
which is `1` at the frame (precision of the final frame), where κ is fixed before g; hence the premise. -/
theorem numeric_166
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
        κ.q =
          AhlbergHoffman.Strict.R415.Recipes.Access.cutColorCount
            (AhlbergHoffman.Strict.R415.Closure.sourceDesign p
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r))
            (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.envelopeRadius
                  (AhlbergHoffman.Strict.R415.Closure.sourceDesign p
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r))
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H +
                (AhlbergHoffman.Strict.R415.Closure.sourceDesign p
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
                    ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r)).supportRadius +
              (2 : ℕ))) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  obtain rfl := Proofs.NumericClauses4.access_inv hPF hp hMoment hμ f r o hκ
  rw [Proofs.NumericClauses4.plan_H hPF hp hMoment hμ f r, Proofs.NumericClauses4.candidates_eq hPF hp hMoment hμ f r]
  exact Proofs.NumericClauses4.accessU_q_eq hPF hp hMoment hμ f r o (hChoice hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. The chosen budget is compared at the ACTUAL design, which is a slab design
only at the chosen frame (precision of the final frame); hence the premise. -/
theorem numeric_167
    (_hChoice : closure_statement% @source_frame_exists) :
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
        (10 : ℝ) *
            AhlbergHoffman.Strict.R415.Closure.corridorMeanBudget hPF hp hMoment hμ
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).Cnet
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r) f
              (AhlbergHoffman.Strict.R415.Closure.sourceDesign p
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r)) ≤
          κ.C₀) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  obtain rfl := Proofs.NumericClauses4.access_inv hPF hp hMoment hμ f r o hκ
  rw [Proofs.NumericClauses4.plan_H hPF hp hMoment hμ f r, Proofs.NumericClauses4.plan_Cnet hPF hp hMoment hμ f r, Proofs.NumericClauses4.candidates_eq hPF hp hMoment hμ f r]
  exact Proofs.NumericClauses5.corridor_le_C₀ hPF hp hMoment hμ f r o (source_frame_exists hPF hp hMoment hμ f r)

/-- Clause OrderedNumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. The chosen budgets are compared at the ACTUAL design, which is a slab design
only at the chosen frame (precision of the final frame); hence the premise. -/
theorem numeric_168
    (_hChoice : closure_statement% @source_frame_exists) :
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
        (20 : ℝ) *
              AhlbergHoffman.Strict.R415.Closure.corridorMeanBudget hPF hp hMoment hμ
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).Cnet
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r) f
                (AhlbergHoffman.Strict.R415.Closure.sourceDesign p
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g o
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).candidates f r)) +
            AhlbergHoffman.Strict.R415.Closure.endpointMeanBudget hPF hp hMoment hμ
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).Cnet f ≤
          κ.C₁) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r o κ hκ
  obtain rfl := Proofs.NumericClauses4.access_inv hPF hp hMoment hμ f r o hκ
  rw [Proofs.NumericClauses4.plan_H hPF hp hMoment hμ f r, Proofs.NumericClauses4.plan_Cnet hPF hp hMoment hμ f r, Proofs.NumericClauses4.candidates_eq hPF hp hMoment hμ f r]
  exact Proofs.NumericClauses5.corridor_endpoint_le_C₁ hPF hp hMoment hμ f r o (source_frame_exists hPF hp hMoment hμ f r)

end AhlbergHoffman.Strict.R415.Closure
