/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Numeric.ChoiceExistence

public import AhlbergHoffman.Strict.R415.Closure.Defs.Choices
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses1.Bounds

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Clause OrderedNumeric.1 of the ordered numeric witness. -/
theorem numeric_1 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ),
      (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).C₁) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f
  exact le_max_left _ _

/-- Clause OrderedNumeric.2.1.geometry_s of the ordered numeric witness. -/
theorem numeric_2
    (hChoice : closure_statement% @source_frame_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g.s = r.s) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact (Classical.epsilon_spec (hChoice hPF hp hMoment hμ f r)).1

/-- Clause OrderedNumeric.2.1.near_a of the ordered numeric witness. -/
theorem numeric_3
    (hChoice : closure_statement% @source_frame_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      ‖(((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g.frame.symm :
                (Fin (2 : ℕ) → ℝ) → AhlbergHoffman.Plane)
              (Pi.single (0 : Fin (2 : ℕ)) (1 : ℝ)) -
            f.a‖ <
        r.η) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  have hfb : (0 : ℝ) ≤ sourceFrameBudget f := by
    unfold sourceFrameBudget
    positivity
  exact lt_of_lt_of_le (Classical.epsilon_spec (hChoice hPF hp hMoment hμ f r)).2.1
    (Proofs.NumericClauses1.precision_le r.hη hfb)

/-- Clause OrderedNumeric.2.1.near_b of the ordered numeric witness. -/
theorem numeric_4
    (hChoice : closure_statement% @source_frame_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      ‖(((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).g.frame.symm :
                (Fin (2 : ℕ) → ℝ) → AhlbergHoffman.Plane)
              (Pi.single (1 : Fin (2 : ℕ)) (1 : ℝ)) -
            f.b‖ <
        r.η) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  have hfb : (0 : ℝ) ≤ sourceFrameBudget f := by
    unfold sourceFrameBudget
    positivity
  exact lt_of_lt_of_le (Classical.epsilon_spec (hChoice hPF hp hMoment hμ f r)).2.2.1
    (Proofs.NumericClauses1.precision_le r.hη hfb)

/-- Clause OrderedNumeric.2.1.M₀_pos of the ordered numeric witness. -/
theorem numeric_5 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).M₀) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact lt_of_lt_of_le one_pos (le_max_left _ _)

/-- Clause OrderedNumeric.2.1.ζ_pos of the ordered numeric witness. -/
theorem numeric_6 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).ζ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  have hH : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Hstar := by
    show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
    positivity
  exact (Proofs.NumericClauses2.zeta_pos r.hε hH)

/-- Clause OrderedNumeric.2.1.c_pos of the ordered numeric witness. -/
theorem numeric_7 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).c) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  show (0 : ℝ) < 1 / 4
  norm_num

/-- Clause OrderedNumeric.2.1.e_pos of the ordered numeric witness. -/
theorem numeric_8 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (0 : ℝ) < ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).e) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  have hH : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Hstar := by
    show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
    positivity
  exact (Proofs.NumericClauses2.e_pos (Proofs.NumericClauses2.zeta_pos r.hε hH) (Nat.cast_nonneg _))

/-- Clause OrderedNumeric.2.1.e_le_ζ of the ordered numeric witness. -/
theorem numeric_9 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).e ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).ζ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact min_le_left _ _

/-- Clause OrderedNumeric.2.1.small of the ordered numeric witness. -/
theorem numeric_10 :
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
          ((((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).C *
                ((↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).q : ℝ) +
                  (2 : ℝ)) +
              (3 : ℝ)) *
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).e) <
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).c *
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).ζ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  have hH : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Hstar := by
    show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
    positivity
  exact Proofs.NumericClauses1.e_bound (Proofs.NumericClauses2.zeta_pos r.hε hH) (Nat.cast_nonneg _)

/-- Clause OrderedNumeric.2.1.T_nonneg of the ordered numeric witness. -/
theorem numeric_11 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).T) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact le_max_left _ _

/-- Clause OrderedNumeric.2.1.C_nonneg of the ordered numeric witness. -/
theorem numeric_12 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).C) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  show (0 : ℝ) ≤ 4
  norm_num

/-- Clause OrderedNumeric.2.1.a₀_nonneg of the ordered numeric witness. -/
theorem numeric_13 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).a₀) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  have hH : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Hstar := by
    show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
    positivity
  exact le_min (by norm_num) (div_nonneg (Proofs.NumericClauses2.e_pos (Proofs.NumericClauses2.zeta_pos r.hε hH) (Nat.cast_nonneg _)).le (by positivity))

/-- Clause OrderedNumeric.2.1.ν_nonneg of the ordered numeric witness. -/
theorem numeric_14 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).ν) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  have hH : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Hstar := by
    show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
    positivity
  exact (Proofs.NumericClauses2.nu_pos (Proofs.NumericClauses2.e_pos (Proofs.NumericClauses2.zeta_pos r.hε hH) (Nat.cast_nonneg _))).le

/-- Clause OrderedNumeric.2.1.T_le_M₀ of the ordered numeric witness. -/
theorem numeric_15 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).T ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).M₀) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact (le_max_left _ _).trans (le_max_right _ _)

/-- Clause OrderedNumeric.2.1.menu_length of the ordered numeric witness. -/
theorem numeric_16 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).A /
          (↑(↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).J : ℕ) : ℝ) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).e) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  have hH : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Hstar := by
    show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
    positivity
  exact Proofs.NumericClauses1.J_bound (Proofs.NumericClauses2.e_pos (Proofs.NumericClauses2.zeta_pos r.hε hH) (Nat.cast_nonneg _))

/-- Clause OrderedNumeric.2.1.irregular of the ordered numeric witness. -/
theorem numeric_17 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      ((↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).q : ℝ) *
              AhlbergHoffman.Strict.R415.P7.dyadicMenuMax
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).M₀
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).J +
            (2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).T) *
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).a₀ ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).e) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  have hH : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Hstar := by
    show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
    positivity
  exact Proofs.NumericClauses1.a0_bound (Proofs.NumericClauses2.e_pos (Proofs.NumericClauses2.zeta_pos r.hε hH) (Nat.cast_nonneg _))

/-- Clause OrderedNumeric.2.1.row_error of the ordered numeric witness. -/
theorem numeric_18 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).C *
            ((↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).q : ℝ) *
                AhlbergHoffman.Strict.R415.P7.dyadicMenuMax
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).M₀
                  ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).J +
              (2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).T) *
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).ν ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).e) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  have hH : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Hstar := by
    show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
    positivity
  exact Proofs.NumericClauses1.nu_bound (Proofs.NumericClauses2.e_pos (Proofs.NumericClauses2.zeta_pos r.hε hH) (Nat.cast_nonneg _))

/-- Clause OrderedNumeric.2.1.H_nonneg of the ordered numeric witness. -/
theorem numeric_19 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (_r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (0 : ℝ) ≤ ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).Hstar) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
  positivity

/-- Clause OrderedNumeric.2.1.coefficient_nonneg of the ordered numeric witness. -/
theorem numeric_20 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (0 : ℝ) ≤
        (2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).Gstar *
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).C₀ +
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).Hstar *
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).CV +
          (2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).Kδ) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  have hH : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Hstar := by
    show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
    positivity
  have hG : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Gstar := by
    show (0 : ℝ) ≤ 4 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1)
    positivity
  have hC0 : (1 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).C₀ := le_max_left _ _
  have hCV : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).CV := le_max_left _ _
  have hK : (0 : ℝ) ≤ ((sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).Kδ :=
    le_max_left _ _
  have hX : (0 : ℝ) ≤ 2 * (sourceConstants hPF hp hMoment hμ f).Gstar *
      (sourceConstants hPF hp hMoment hμ f).C₀ + (sourceConstants hPF hp hMoment hμ f).Hstar *
      (sourceConstants hPF hp hMoment hμ f).CV +
      2 * ((sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).Kδ :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) (by linarith))
      (mul_nonneg hH hCV)) (mul_nonneg (by norm_num) hK)
  exact hX

/-- Clause OrderedNumeric.2.1.failed_test_budget of the ordered numeric witness. -/
theorem numeric_21 :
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
              (((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).Lstar +
                (1 : ℝ)) *
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).C₀ *
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).δ ≤
        r.ε / (3 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  have hL : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Lstar := by
    show (0 : ℝ) ≤ 8 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1)
    positivity
  have hC0 : (1 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).C₀ := le_max_left _ _
  exact Proofs.NumericClauses1.delta_bound r.hε hL hC0

/-- Clause OrderedNumeric.2.1.lower_cap_budget of the ordered numeric witness. -/
theorem numeric_22 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      ((2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).Gstar *
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).C₀ +
              ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).Hstar *
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).CV +
            (2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).Kδ) *
          (((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).C₀ /
            ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).M₀) ≤
        r.ε / (3 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  have hH : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Hstar := by
    show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
    positivity
  have hG : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Gstar := by
    show (0 : ℝ) ≤ 4 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1)
    positivity
  have hC0 : (1 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).C₀ := le_max_left _ _
  have hCV : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).CV := le_max_left _ _
  have hK : (0 : ℝ) ≤ ((sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).Kδ :=
    le_max_left _ _
  have hX : (0 : ℝ) ≤ 2 * (sourceConstants hPF hp hMoment hμ f).Gstar *
      (sourceConstants hPF hp hMoment hμ f).C₀ + (sourceConstants hPF hp hMoment hμ f).Hstar *
      (sourceConstants hPF hp hMoment hμ f).CV +
      2 * ((sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).Kδ :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) (by linarith))
      (mul_nonneg hH hCV)) (mul_nonneg (by norm_num) hK)
  exact Proofs.NumericClauses1.M0_bound hX (lt_of_lt_of_le one_pos hC0) r.hε

/-- Clause OrderedNumeric.2.1.cap_error_budget of the ordered numeric witness. -/
theorem numeric_23 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f).Hstar + (1 : ℝ)) *
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).ζ ≤
        r.ε / (3 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  have hH : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Hstar := by
    show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
    positivity
  exact Proofs.NumericClauses1.zeta_bound r.hε hH

/-- Clause OrderedNumeric.2.2.1.1 of the ordered numeric witness. -/
theorem numeric_24 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).H = (66 : ℕ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  rfl

/-- Clause OrderedNumeric.2.2.1.2.1 of the ordered numeric witness. -/
theorem numeric_25 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).Cnet = (100 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  rfl

/-- Clause OrderedNumeric.2.2.1.2.2 of the ordered numeric witness. -/
theorem numeric_26 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀ (f : AhlbergHoffman.Strict.FlatFace μ)
      (r :
        AhlbergHoffman.Strict.R415.Integrator.Request
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.constants f)),
      (2 : ℕ) ≤ (↑((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule.plan f r).links : ℕ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ f r
  exact le_of_eq rfl

/-- Clause OrderedNumeric.2.2.2.1.two_links of the ordered numeric witness. -/
theorem numeric_27 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule),
      (2 : ℕ) ≤ (↑I.plan.links : ℕ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I
  exact le_of_eq rfl

/-- Clause OrderedNumeric.2.2.2.1.geometry_s of the ordered numeric witness. -/
theorem numeric_28
    (hChoice : closure_statement% @source_frame_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule),
      I.plan.g.s = I.request.s) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I
  exact (Classical.epsilon_spec (hChoice hPF hp hMoment hμ I.f I.request)).1

/-- Clause OrderedNumeric.2.2.2.1.phase_divisor of the ordered numeric witness. -/
theorem numeric_29 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule),
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (↑I.n : ℕ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I
  exact (Dvd.intro _ rfl).trans I.divisible

/-- Clause OrderedNumeric.2.2.2.1.local_side.plan.radius of the ordered numeric witness. -/
theorem numeric_30 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule),
      (64 : ℕ) ≤ I.plan.H) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I
  show (64 : ℕ) ≤ 66
  norm_num

/-- Clause OrderedNumeric.2.2.2.1.local_side.plan.coefficient of the ordered numeric witness. -/
theorem numeric_31 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule),
      (100 : ℝ) ≤ I.plan.Cnet) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I
  exact le_of_eq rfl

/-- Clause OrderedNumeric.2.2.2.1.local_side.divisible of the ordered numeric witness. -/
theorem numeric_32 :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule),
      AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I
  exact (Dvd.intro_left _ rfl).trans I.divisible

/-- Clause OrderedNumeric.2.2.2.1.local_side.large of the ordered numeric witness. -/
theorem numeric_33
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule),
      AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I
  exact (Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ (hChoice hPF hp hMoment hμ) I).2.2.1

/-- Clause OrderedNumeric.2.2.2.1.fine of the ordered numeric witness. -/
theorem numeric_34
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule),
      ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖ / (↑(↑I.n : ℕ) : ℝ) ≤
        (↑I.plan.g.s : ℝ) / (1000 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I
  exact (Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ (hChoice hPF hp hMoment hμ) I).2.1

/-- Clause OrderedNumeric.2.2.2.1.rows of the ordered numeric witness. -/
theorem numeric_35
    (hChoice : closure_statement% @source_frame_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule),
      ∃ (q : ℤ), I.plan.g.s * (↑(↑I.plan.phaseSize : ℕ) : ℚ) = (128 : ℚ) * (↑q : ℚ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I
  have hg : I.plan.g.s = I.request.s :=
    (Classical.epsilon_spec (hChoice hPF hp hMoment hμ I.f I.request)).1
  have hps : ((I.plan.phaseSize : ℕ) : ℚ) =
      ((128 * I.request.s.den * (⌈10000 / (I.request.s : ℝ)⌉₊ + 1) : ℕ) : ℚ) := rfl
  rw [hg, hps]
  refine ⟨I.request.s.num * ((⌈10000 / (I.request.s : ℝ)⌉₊ : ℤ) + 1), ?_⟩
  push_cast
  have h := Rat.mul_den_eq_num I.request.s
  linear_combination (128 * ((⌈10000 / (I.request.s : ℝ)⌉₊ : ℚ) + 1)) * h

/-- Clause OrderedNumeric.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_36
    (hChoice : closure_statement% @source_threshold_exists) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F]
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ),
  (F : Set NNReal → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal) →
    ∀
      (I :
        AhlbergHoffman.Strict.R415.Integrator.Run P p
          (AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).schedule),
      (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I
  exact (Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ (hChoice hPF hp hMoment hμ) I).1

/-- Clause OrderedNumeric.2.2.2.2.2.1.1 of the ordered numeric witness. -/
theorem numeric_37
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
      |((↑μ : Seminorm ℝ AhlbergHoffman.Plane) : AhlbergHoffman.Plane → ℝ)
              (AhlbergHoffman.toPlane (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ))) -
            (I.f.h : AhlbergHoffman.Plane → ℝ)
              (AhlbergHoffman.toPlane (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)))| ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).B) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ (hChoice hPF hp hMoment hμ) I).2.2.2 o).1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.1 of the ordered numeric witness. -/
theorem numeric_38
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
      AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ)) *
          AhlbergHoffman.Strict.latticeL1 (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)) ≤
        (↑(↑I.n : ℕ) : ℝ) ^ ((↑I.plan.lengthPower : ℝ) + (2 : ℝ))) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.1 of the ordered numeric witness. -/
theorem numeric_39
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
      (↑(↑I.n : ℕ) : ℝ) ^ AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)) +
          (2 : ℝ) * AhlbergHoffman.Strict.muMax μ ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).c₁ *
            (↑(↑I.n : ℕ) : ℝ) /
          (2 : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_40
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
      (_o : Fin (2 : ℕ)),
      (3 : ℝ) *
          ((↑(↑I.n : ℕ) : ℝ) ^ AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)) +
            (2 : ℝ) * AhlbergHoffman.Strict.muMax μ) ≤
        (↑(↑I.n : ℕ) : ℝ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_41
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
          (((↑(↑I.n : ℕ) : ℝ) ^ AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)) +
                (2 : ℝ) * AhlbergHoffman.Strict.muMax μ) /
              (↑(↑I.n : ℕ) : ℝ) +
            (2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).lam) ≤
        Min.min (((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).c₁ / (2 : ℝ))
            (1 : ℝ) *
          ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).θh) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_42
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
      (AhlbergHoffman.Strict.latticeL1 (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)) ^
                  AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)) +
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).B +
              (2 : ℝ) *
                ((↑(↑I.n : ℕ) : ℝ) ^ AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)) +
                  (2 : ℝ) * AhlbergHoffman.Strict.muMax μ) +
            (2 : ℝ) * ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).lam *
              (↑(↑I.n : ℕ) : ℝ)) /
          I.β ≤
        I.plan.e * AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_43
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
      ‖((1 : ℝ) / (↑(↑I.n : ℕ) : ℝ)) •
              AhlbergHoffman.toPlane (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)) -
            AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ) •
              AhlbergHoffman.Strict.R415.Recipes.Extraction.orientEnd I.f o‖ ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).dmod *
          AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_44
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
      ((1 : ℝ) - ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).dmod) *
          AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ) ≤
        ((↑μ : Seminorm ℝ AhlbergHoffman.Plane) : AhlbergHoffman.Plane → ℝ)
          (((1 : ℝ) / (↑(↑I.n : ℕ) : ℝ)) •
            AhlbergHoffman.toPlane (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)))) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_45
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
      ((↑μ : Seminorm ℝ AhlbergHoffman.Plane) : AhlbergHoffman.Plane → ℝ)
            (AhlbergHoffman.toPlane (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ))) +
          AhlbergHoffman.Strict.latticeL1 (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)) ^
            AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)) ≤
        (↑(↑I.n : ℕ) : ℝ) * AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ) +
          (‖I.f.h‖ + ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).B +
            AhlbergHoffman.Strict.latticeL1 (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)) ^
              AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)))) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.1

/-- Clause OrderedNumeric.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 of the ordered numeric witness. -/
theorem numeric_46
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
      (‖I.f.h‖ + ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).B +
              AhlbergHoffman.Strict.latticeL1
                  (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)) ^
                AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ)) +
            AhlbergHoffman.Strict.R415.Recipes.Extraction.fineSlack μ
                (AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o) (↑(↑I.n : ℕ) : ℝ)
                (AhlbergHoffman.Strict.R415.Geometry.extractionChi (Min.min p (2 : ℝ))) *
              AhlbergHoffman.Strict.R415.Recipes.Extraction.fineCountBound
                (AhlbergHoffman.Strict.R415.Integrator.orientedFrame I.plan.g o) (↑(↑I.n : ℕ) : ℝ)
                (AhlbergHoffman.Strict.R415.Recipes.Extraction.lengthConstant P F μ (Min.min p (2 : ℝ)))
                (AhlbergHoffman.Strict.latticeL1
                  (AhlbergHoffman.Strict.R415.Recipes.Extraction.target I.plan o (↑I.n : ℕ)))
                ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).ϱ) /
          (↑(↑I.n : ℕ) : ℝ) ≤
        ((AhlbergHoffman.Strict.R415.Closure.sourceOrderedData hPF hp hMoment hμ).fine I.f I.request o).dmod *
          AhlbergHoffman.Strict.R415.Recipes.Extraction.scaleN I.plan.lengthPower (↑I.n : ℕ)) := by
  intro P _ p μ F _ hPF hp hMoment hμ _ I o
  exact ((Proofs.NumericClauses2.sourceThreshold_run hPF hp hMoment hμ (hChoice hPF hp hMoment hμ) I).2.2.2 o).2.2.2.2.2.2.2.2.2.1

end AhlbergHoffman.Strict.R415.Closure
