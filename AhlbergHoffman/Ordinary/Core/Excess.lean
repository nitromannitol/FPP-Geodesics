/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Infra.Shape.Radial

/-!
# The excess of passage through a site

Source: Part I, Section 1 (the displayed excess), Part I, Section 7 (`L_w(b, z)`), Part I, Section 9
(`(9.3a)`), Part I, Section 11 (`(11.1)`: the limiting excess `d_q(y)` of a line is the limit of
`T(y, q_{-N}) + T(y, q_N) − T(q_{-N}, q_N)`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Ordinary

/-- **Excess of passage through `x`** (Part I, Sections 7 and 9): `L_x(b, z) = T(b, x) + T(x, z) − T(b, z)`. -/
noncomputable def passExcess (ω : Config) (x b z : ℤ × ℤ) : ℝ :=
  (passageTime ω b x : ℝ) + passageTime ω x z - passageTime ω b z

/-- The excess of passage is nonnegative (triangle inequality for passage times). -/
theorem passExcess_nonneg (ω : Config) (x b z : ℤ × ℤ) : 0 ≤ passExcess ω x b z := by
  have h : (passageTime ω b z : ℝ) ≤ passageTime ω b x + passageTime ω x z := by
    exact_mod_cast Shape.passageTime_triangle ω b x z
  unfold passExcess
  linarith

/-- The excess of passage is symmetric in the two terminals `b`, `z`. -/
theorem passExcess_symm (ω : Config) (x b z : ℤ × ℤ) : passExcess ω x b z = passExcess ω x z b := by
  unfold passExcess
  rw [Shape.passageTime_symm ω b x, Shape.passageTime_symm ω x z, Shape.passageTime_symm ω b z]
  ring

end AhlbergHoffman.Ordinary
