/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# First return times and induced maps: definitions

Generic definitions for the induced (first-return) systems of the induced Atkinson recurrence and of
the proof that the corner end intervals are empty.

* `firstReturnTime T U x`: the least `n ≥ 1` with `T^[n] x ∈ U`, and `0` when `x` never returns.
* `firstReturnMap T U x = T^[firstReturnTime T U x] x` (so `x` itself when it never returns).
* `biRecurrentSet T U`: the points of `U` returning to `U` infinitely often in forward and in backward time under
  an invertible `T`; on it the first return map is a bijection (two-sided Poincaré recurrence).
* `returnTimeSum T U k x = ∑_{i<k} firstReturnTime T U ((firstReturnMap T U)^[i] x)`: the `k`-th return time `n_k`.
-/

@[expose] public section

open Filter

namespace AhlbergHoffman.A2.PartE

variable {α : Type*}

open Classical in
/-- The first return time of `x` to `U` under `T`: the least `n ≥ 1` with `T^[n] x ∈ U`, or `0` if there is
none. -/
noncomputable def firstReturnTime (T : α → α) (U : Set α) (x : α) : ℕ :=
  if h : ∃ n, 0 < n ∧ T^[n] x ∈ U then Nat.find h else 0

/-- The first return map `x ↦ T^[firstReturnTime T U x] x` (the identity at points that never return). -/
noncomputable def firstReturnMap (T : α → α) (U : Set α) (x : α) : α :=
  T^[firstReturnTime T U x] x

/-- The two-sided recurrent part of `U` for a measurable equivalence `T`: the points of `U` that visit `U`
infinitely often under `T` and under `T.symm`. -/
def biRecurrentSet [MeasurableSpace α] (T : α ≃ᵐ α) (U : Set α) : Set α :=
  {x | x ∈ U ∧ (∃ᶠ n in atTop, T^[n] x ∈ U) ∧ ∃ᶠ n in atTop, T.symm^[n] x ∈ U}

/-- The `k`-th return time `n_k(x) = ∑_{i<k} r_U(T_U^i x)` of `x` to `U`. -/
noncomputable def returnTimeSum (T : α → α) (U : Set α) (k : ℕ) (x : α) : ℕ :=
  birkhoffSum (firstReturnMap T U) (firstReturnTime T U) k x

end AhlbergHoffman.A2.PartE
