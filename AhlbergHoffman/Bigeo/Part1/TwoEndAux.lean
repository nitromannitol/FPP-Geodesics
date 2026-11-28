/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Metric.Box
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm

/-!
# Two-end shape form from the uniform shape estimate

The uniform estimate `|T(x, y) - μ(y - x)| ≤ ε (|x| + |y|) + K` of `R418` gives the two-end limit
along the cofinite filter of pairs.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

theorem ae_tendsto_twoEnd_aux (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, Tendsto (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      |(passageTime ω p.1 p.2 : ℝ) - μ.1 (toPlane (p.2 - p.1))| /
        (‖toPlane p.1‖ + ‖toPlane p.2‖)) cofinite (𝓝 0) := by
  filter_upwards [R418.ae_abs_passageTime_sub_le hP hμ] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK0, hK⟩ := hω (ε / 2) (by positivity)
  set c : ℝ := 2 * K / ε + 1 with hc
  have hfin : {p : (ℤ × ℤ) × (ℤ × ℤ) | ‖toPlane p.1‖ < c ∧ ‖toPlane p.2‖ < c}.Finite :=
    (R418.finite_setOf_norm_toPlane_lt c).prod (R418.finite_setOf_norm_toPlane_lt c)
  rw [Filter.eventually_cofinite]
  refine hfin.subset fun p hp => ?_
  by_contra hcon
  simp only [mem_ofPred_eq, not_and_or, not_lt] at hcon
  have hs : c ≤ ‖toPlane p.1‖ + ‖toPlane p.2‖ := by
    rcases hcon with h | h <;> linarith [norm_nonneg (toPlane p.1), norm_nonneg (toPlane p.2)]
  have hpos : 0 < ‖toPlane p.1‖ + ‖toPlane p.2‖ := by
    have : 0 < c := by positivity
    linarith
  have hb := hK p.1 p.2
  rw [← R418.toPlane_sub] at hb
  have hKc : 2 * K / ε < ‖toPlane p.1‖ + ‖toPlane p.2‖ := by linarith
  rw [div_lt_iff₀ hε] at hKc
  apply hp
  rw [Real.dist_eq, sub_zero, abs_div, abs_abs, abs_of_pos hpos, div_lt_iff₀ hpos]
  nlinarith

theorem ae_tendsto_twoEnd_of_A1 (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, Tendsto (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      |(passageTime ω p.1 p.2 : ℝ) - μ.1 (toPlane (p.2 - p.1))| /
        (‖toPlane p.1‖ + ‖toPlane p.2‖)) cofinite (𝓝 0) := by
  obtain ⟨F, hF, hIID, -, -⟩ := hP
  exact ae_tendsto_twoEnd_aux P F hIID μ hμ

end AhlbergHoffman.Bigeo.Part1
