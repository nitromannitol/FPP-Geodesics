/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Label budget helpers: reverse Fatou

The real-variable and Fatou parts of the label budget bound: if the
marks `T m` are measurable with `P'(T m) = q`, and almost surely `b m_N ≤ (w l + ε) N + C_ε` for every
`ε > 0`, then `q / l ≤ w / b`.
-/

@[expose] public section

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace AhlbergHoffman.Bigeo.Part2.LabelBudget

/-- The real-variable step: the counting bound gives a bound on `cnt (N+1) / ((N+1) l)` for large `N`. -/
theorem eventually_ratio_le (b l w : ℝ) (hb : 0 < b) (hl : 0 < l) (c : ℕ → ℝ)
    (h : ∀ ε > 0, ∃ C : ℝ, ∀ N : ℕ, b * c N ≤ (w * l + ε) * N + C) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, c (N + 1) / (((N : ℝ) + 1) * l) ≤ w / b + δ := by
  obtain ⟨C, hC⟩ := h (b * l * δ / 2) (by positivity)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * |C| / (b * l * δ))
  filter_upwards [eventually_ge_atTop N0] with N hN
  have h1 := hC (N + 1)
  push_cast at h1
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN0' : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : 2 * |C| < b * l * δ * ((N : ℝ) + 1) := by
    rw [div_lt_iff₀ (by positivity)] at hN0
    have := mul_le_mul_of_nonneg_right hN0' (by positivity : (0 : ℝ) ≤ b * l * δ)
    have hp : 0 < b * l * δ := by positivity
    nlinarith [this, hp]
  rw [div_le_iff₀ (by positivity)]
  have h3 : C ≤ |C| := le_abs_self C
  have h4 : c (N + 1) * b ≤ (w / b + δ) * (((N : ℝ) + 1) * l) * b := by
    have : (w / b + δ) * (((N : ℝ) + 1) * l) * b = (w * l) * ((N : ℝ) + 1) + δ * b * l * ((N : ℝ) + 1) := by
      field_simp
    rw [this]
    nlinarith
  exact le_of_mul_le_mul_right h4 hb

/-- `limsup` of `ofReal (F N)` is at most `ofReal x` if `F N ≤ x + δ` eventually for every `δ > 0`. -/
theorem limsup_ofReal_le (F : ℕ → ℝ) (x : ℝ) (hF : ∀ δ > 0, ∀ᶠ N : ℕ in atTop, F N ≤ x + δ) :
    limsup (fun N => ENNReal.ofReal (F N)) atTop ≤ ENNReal.ofReal x := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hF δ (by exact_mod_cast hδ)] with N hN
  calc ENNReal.ofReal (F N) ≤ ENNReal.ofReal (x + δ) := ENNReal.ofReal_le_ofReal hN
    _ ≤ ENNReal.ofReal x + δ := by
        refine (ENNReal.ofReal_add_le).trans ?_
        simp
end AhlbergHoffman.Bigeo.Part2.LabelBudget
