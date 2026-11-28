/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PassageTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Bond interpolation of potentials and closed line integrals on lattice walks

Part II, (5.3), (5.7) and Sections 5.1 and 5.2. On an oriented bond `xy` with `D = T(x, y)` every potential `f` is
extended by `f(h) = max {f(x) - h, f(y) + h - D}`, `0 ≤ h ≤ D`. We parametrize every step of a closed
walk by its completed fraction `t ∈ [0, 1]` (`h = t D`), as in the column comparison, where a step and
its projection share the parameter; a stay (`x = y`, `D = 0`) gives the constant `f(x)`. The closed
integral `∮ f dg` is the sum over the steps of `∫₀¹ f(t) g'(t) dt` (the integral is independent of the
parametrization).

* `bondPath fx fy D t = max (fx - t D) (fy + t D - D)`;
* `stepFn ω f x y`: the interpolated potential on the step `xy`, `t ↦ bondPath (f x) (f y) (T(x, y)) t`;
* `bondIntegral ω f g x y = ∫₀¹ stepFn ω f x y t · (stepFn ω g x y)'(t) dt`;
* `loopIntegral ω f g W`: `∮_W f dg` along the closed walk listed by `W` (consecutive entries, and the
  closing step from the last entry to the first).
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- The bond interpolation (Part II, Section 5.1) at completed fraction `t` of a bond of
length `D` whose endpoint values are `fx`, `fy`: `max {fx - t D, fy + t D - D}`. -/
def bondPath (fx fy D t : ℝ) : ℝ :=
  max (fx - t * D) (fy + t * D - D)

/-- The interpolated potential `f` on the oriented step `xy`, as a function of the completed fraction
`t ∈ [0, 1]`, with bond length `D = T(x, y)`. -/
noncomputable def stepFn (ω : Config) (f : ℤ × ℤ → ℝ) (x y : ℤ × ℤ) (t : ℝ) : ℝ :=
  bondPath (f x) (f y) (passageTime ω x y) t

/-- `∫ f dg` along the oriented step `xy`, both potentials interpolated on the bond. -/
noncomputable def bondIntegral (ω : Config) (f g : ℤ × ℤ → ℝ) (x y : ℤ × ℤ) : ℝ :=
  ∫ t in (0 : ℝ)..1, stepFn ω f x y t * deriv (stepFn ω g x y) t

/-- The closed integral `∮_W f dg` along the closed walk whose consecutive vertices are listed by `W`
(the last step returns from the last entry to the first). -/
noncomputable def loopIntegral (ω : Config) (f g : ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) : ℝ :=
  ((W.zip (W.rotate 1)).map fun p => bondIntegral ω f g p.1 p.2).sum

/-- At the initial end of the bond the interpolation takes the value `fx`, provided the endpoint
values differ by at most the bond length. -/
theorem bondPath_zero {fx fy D : ℝ} (h : |fx - fy| ≤ D) : bondPath fx fy D 0 = fx := by
  have h' := (abs_le.mp h).1
  simp only [bondPath, zero_mul, sub_zero]
  exact max_eq_left (by linarith)

/-- At the terminal end of the bond the interpolation takes the value `fy`, provided the endpoint
values differ by at most the bond length. -/
theorem bondPath_one {fx fy D : ℝ} (h : |fx - fy| ≤ D) : bondPath fx fy D 1 = fy := by
  have h' := (abs_le.mp h).2
  simp only [bondPath, one_mul, add_sub_cancel_right]
  exact max_eq_right (by linarith)

/-- The bond interpolation is symmetric under reversing the bond. -/
theorem bondPath_symm (fx fy D t : ℝ) : bondPath fy fx D (1 - t) = bondPath fx fy D t := by
  unfold bondPath
  rw [max_comm]
  congr 1 <;> ring

/-- Adding a constant to both endpoint values adds it to the interpolation. -/
theorem bondPath_add_const (fx fy D t c : ℝ) :
    bondPath (fx + c) (fy + c) D t = bondPath fx fy D t + c := by
  unfold bondPath
  rw [← max_add_add_right]
  congr 1 <;> ring

/-- On a stay (`D = 0`) the interpolation is the larger endpoint value. -/
theorem bondPath_zero_length (fx fy t : ℝ) : bondPath fx fy 0 t = max fx fy := by
  simp [bondPath]

/-- The interpolation is at least the first affine branch. -/
theorem le_bondPath_left (fx fy D t : ℝ) : fx - t * D ≤ bondPath fx fy D t :=
  le_max_left _ _

/-- The interpolation is at least the second affine branch. -/
theorem le_bondPath_right (fx fy D t : ℝ) : fy + t * D - D ≤ bondPath fx fy D t :=
  le_max_right _ _

/-- The interpolated potential takes the value `f x` at the initial end of the step `xy` when `f`
is `T`-Lipschitz along the bond. -/
theorem stepFn_zero {ω : Config} {f : ℤ × ℤ → ℝ} {x y : ℤ × ℤ}
    (h : |f x - f y| ≤ (passageTime ω x y : ℝ)) : stepFn ω f x y 0 = f x :=
  bondPath_zero h

/-- The interpolated potential takes the value `f y` at the terminal end of the step `xy` when `f`
is `T`-Lipschitz along the bond. -/
theorem stepFn_one {ω : Config} {f : ℤ × ℤ → ℝ} {x y : ℤ × ℤ}
    (h : |f x - f y| ≤ (passageTime ω x y : ℝ)) : stepFn ω f x y 1 = f y :=
  bondPath_one h

/-- A stay (`x = y`) has bond length zero. -/
theorem passageTime_self_eq_zero (ω : Config) (x : ℤ × ℤ) : passageTime ω x x = 0 := by
  refine le_antisymm ?_ zero_le
  calc passageTime ω x x
      ≤ walkCost ω (SimpleGraph.Walk.nil : grid.Walk x x) := ciInf_le (OrderBot.bddBelow _) _
    _ = 0 := by simp [walkCost]

/-- On a stay `x = y` the interpolated potential is the constant `f x`. -/
theorem stepFn_self (ω : Config) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) (t : ℝ) :
    stepFn ω f x x t = f x := by
  simp [stepFn, bondPath_zero_length, passageTime_self_eq_zero]

/-- A stay contributes nothing to a line integral. -/
theorem bondIntegral_self (ω : Config) (f g : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    bondIntegral ω f g x x = 0 := by
  have : stepFn ω g x x = fun _ => g x := funext (stepFn_self ω g x)
  simp [bondIntegral, this]

/-- The closed integral along the empty walk vanishes. -/
theorem loopIntegral_nil (ω : Config) (f g : ℤ × ℤ → ℝ) : loopIntegral ω f g [] = 0 := by
  simp [loopIntegral]

/-- The closed integral along a one-vertex walk (a single stay) vanishes. -/
theorem loopIntegral_singleton (ω : Config) (f g : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    loopIntegral ω f g [x] = 0 := by
  simp [loopIntegral, bondIntegral_self]

/-- The closed integral along a two-vertex walk is the sum over the step there and the step back. -/
theorem loopIntegral_pair (ω : Config) (f g : ℤ × ℤ → ℝ) (x y : ℤ × ℤ) :
    loopIntegral ω f g [x, y] = bondIntegral ω f g x y + bondIntegral ω f g y x := by
  simp [loopIntegral]

end AhlbergHoffman.A2
