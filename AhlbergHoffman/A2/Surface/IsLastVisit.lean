/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Group.Int

/-!
# Last visits to a box

A2 frozen surface definition. Source: A2-final (`sources/a2/combined.tex`) line 80
(`K_R := [-R, R]² ∩ ℤ²`) and line 381 (representatives of finitely many ends "exit `∂K`" after
their last intersections). See `docs/LEAN-STATEMENTS.md`.
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- `k` is the last index at which the path `g` lies in the box `K_n = [-n, n]² ∩ ℤ²`
(A2-final 80, 381): `g k ∈ K_n` and `g j ∉ K_n` for every `j > k`. -/
def IsLastVisit (g : ℕ → ℤ × ℤ) (n k : ℕ) : Prop :=
  max |(g k).1| |(g k).2| ≤ (n : ℤ) ∧ ∀ j : ℕ, k < j → (n : ℤ) < max |(g j).1| |(g j).2|

end AhlbergHoffman.A2
