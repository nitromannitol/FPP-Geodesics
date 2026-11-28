/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Choices
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Defs.UniformDesign
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice.ConeMargin
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses2.WitnessFacts
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice.ThresholdExists
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice.ExtremeModulus
import Mathlib.Tactic

/-! # Existence of the explicit deterministic choices in order

Constants, candidate geometry, phase denominator, the finite slab maximum and
compact matrix arc precede all caps. The caps precede εy and the fine cone.
The FINAL rational frame is selected only after those tolerances. The remaining
cone margins and scale threshold are last. Epsilon is used only for individual
compactness, density and modulus choices, never for `OrderedNumeric` or an
`OrderedData` satisfying all the conditions at once. Each numerical property is
proved separately.
-/

@[expose] public noncomputable section
open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Extraction
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

include hPF hp hMoment hμ

/-- Density and positive-tolerance existence for the actual final-frame choice. -/
theorem source_frame_exists : ∀ (f : FlatFace μ)
    (r : Request (sourceConstants hPF hp hMoment hμ f)),
    ∃ g : RoadGeometry f,
      sourceFramePredicate f r.s (sourceFramePrecision hPF hp hMoment hμ f r) g := by
  intro f r
  have hs10 : (r.s : ℝ) < 1 / 10 := lt_of_lt_of_le r.hsη (min_le_right _ _)
  have hfb := Proofs.NumericChoice.frameBudget_nonneg f
  have hH : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Hstar := by
    show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
    positivity
  have he : 0 < (sourceRequestData hPF hp hMoment hμ f r).1.e :=
    Proofs.NumericClauses2.e_pos (Proofs.NumericClauses2.zeta_pos r.hε hH) (Nat.cast_nonneg _)
  have hν : 0 < (sourceRequestData hPF hp hMoment hμ f r).1.ν := Proofs.NumericClauses2.nu_pos he
  have hrow := Proofs.NumericChoice.w_row_pos hPF hp hMoment hμ f r 0 he hν
  have ha₀ : 0 < (sourceRequestData hPF hp hMoment hμ f r).1.a₀ :=
    lt_min (by norm_num) (div_pos he (by positivity))
  have hA : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 0).A' := by
    rw [Proofs.NumericChoice.w_A', Proofs.NumericChoice.w_c]
    exact lt_min (div_pos ha₀ (by positivity))
      (lt_min (div_pos hrow.2 (by positivity)) (by norm_num))
  have hV : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 0).V' := by
    rw [Proofs.NumericChoice.w_V']
    exact lt_min (half_pos hA) (div_pos hrow.1 (by norm_num))
  refine Proofs.NumericChoice.frame_exists_of f r.s r.hs hs10
    (π := sourceFramePrecision hPF hp hMoment hμ f r) ?_
  exact Proofs.NumericChoice.precision_pos
    (Proofs.NumericChoice.epsy_pos (one_div_pos.mpr (Nat.cast_pos.mpr (PNat.pos _))) hV)
    (Proofs.NumericChoice.tilt_pos (AccessConstants.thinWidth_pos _ _) hfb) r.hη hfb

/-- Compactness of the actual cone annulus after the selected frame. -/
theorem source_cone_margin_exists_obligation
    (hN186 : closure_statement% @source_frame_exists) :
    ∀ (f : FlatFace μ) (r : Request (sourceConstants hPF hp hMoment hμ f)) (o : Fin 2),
    ∃ pair : ℝ × ℝ, sourceConeMarginPredicate f
      (sourceRequestData hPF hp hMoment hμ f r).1.g
      ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).E
      ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).K o pair := by
  intro f r o
  have hpred := Classical.epsilon_spec (hN186 hPF hp hMoment hμ f r)
  have hs10 : (r.s : ℝ) < 1 / 10 := lt_of_lt_of_le r.hsη (min_le_right _ _)
  have hfb := Proofs.NumericChoice.frameBudget_nonneg f
  exact Proofs.NumericChoice.cone_margin_of _ hpred r.hs hs10
    (Proofs.NumericChoice.tilt_pos (AccessConstants.thinWidth_pos _ _) hfb) (min_le_left _ _)
    (Proofs.NumericChoice.precision_tilt
      (Proofs.NumericChoice.tilt_pos (AccessConstants.thinWidth_pos _ _) hfb) hfb)
    (by
      show (0 : ℝ) < 100 * ((candidateRadius 66 (sourceCandidates p) : ℝ) + 1)
      positivity) o

/-- The cone margins exist, by the existence of the final frame. -/
theorem source_cone_margin_exists :
    ∀ (f : FlatFace μ) (r : Request (sourceConstants hPF hp hMoment hμ f)) (o : Fin 2),
    ∃ pair : ℝ × ℝ, sourceConeMarginPredicate f
      (sourceRequestData hPF hp hMoment hμ f r).1.g
      ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).E
      ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).K o pair := by
  exact source_cone_margin_exists_obligation hPF hp hMoment hμ @source_frame_exists

/-- Existence of an extreme-point modulus for the actual pre-frame fine cone and
mass tolerance in `sourceRequestData`. This is the predicate used by its dmod
epsilon. The two orientations are quantified separately, with no added shape assumption. -/
theorem source_extreme_modulus_exists :
    ∀ (f : FlatFace μ) (r : Request (sourceConstants hPF hp hMoment hμ f)) (o : Fin 2),
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ sourceExtremeMass f o
      ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).Uf
      ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).εf d := by
  intro f r o
  exact Proofs.NumericChoice.source_extreme_modulus hPF hp hMoment hμ f r o

/-- Existence of the one uniform scale threshold. Its
finite list of analytic inequalities is exposed by `sourceThresholdPredicate`, which
the numeric clauses receive as a premise. This is the alternative to assigning one threshold
to each clause. -/
theorem source_threshold_exists_obligation
    (hN186 : closure_statement% @source_frame_exists)
    (hN187 : closure_statement% @source_cone_margin_exists)
    (hN189 : closure_statement% @source_extreme_modulus_exists) :
    ∀ (f : FlatFace μ) (r : Request (sourceConstants hPF hp hMoment hμ f))
      (C c₀ : ℝ), 0 < C → 0 < c₀ →
      ∃ N : ℕ, sourceThresholdPredicate hPF hp hMoment hμ f r C c₀ N := by
  intro f r C c₀ _ hc₀
  have hpred := Classical.epsilon_spec (hN186 hPF hp hMoment hμ f r)
  refine Proofs.NumericChoice.threshold_exists_of hPF hp hMoment hμ f r C c₀ hc₀ fun o => ?_
  obtain ⟨h1, h2, -⟩ := Classical.epsilon_spec (hN187 hPF hp hMoment hμ f r o)
  obtain ⟨h3, -, -⟩ := Classical.epsilon_spec (hN189 hPF hp hMoment hμ f r o)
  exact Proofs.NumericChoice.source_rateFacts hPF hp hMoment hμ f r o hpred h1 h2 h3

/-- The uniform scale threshold exists, by the existence of the frame, the cone margins and the
extreme-point modulus. -/
theorem source_threshold_exists :
    ∀ (f : FlatFace μ) (r : Request (sourceConstants hPF hp hMoment hμ f))
      (C c₀ : ℝ), 0 < C → 0 < c₀ →
      ∃ N : ℕ, sourceThresholdPredicate hPF hp hMoment hμ f r C c₀ N := by
  exact source_threshold_exists_obligation hPF hp hMoment hμ @source_frame_exists @source_cone_margin_exists @source_extreme_modulus_exists

end AhlbergHoffman.Strict.R415.Closure
