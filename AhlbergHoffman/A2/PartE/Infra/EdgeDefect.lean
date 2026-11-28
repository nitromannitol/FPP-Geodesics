/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Infra.Shape.Radial

/-!
# The edge defect of a cocycle

For a cocycle `B` the defect of a directed edge `(x, y)` is `ω_{x,y} - B(x, y)`; it is used in the proof
of the gap-emptiness theorem.

* `cocycleDefect`: the defect of a directed edge;
* `cocycleDefect_nonneg`: the defect of a dominated cocycle is nonnegative.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartE

open AhlbergHoffman AhlbergHoffman.A2

/-- The `B`-defect of the directed edge `(x, y)`: `ω_{x,y} - B(x,y)` when `x ∼ y`, `0` otherwise. -/
noncomputable def cocycleDefect (ω : Config) (B : ℤ × ℤ → ℤ × ℤ → ℝ) (x y : ℤ × ℤ) : ℝ :=
  open Classical in if h : grid.Adj x y then (ω ⟨s(x, y), h⟩ : ℝ) - B x y else 0

theorem cocycleDefect_of_adj {ω : Config} {B : ℤ × ℤ → ℤ × ℤ → ℝ} {x y : ℤ × ℤ} (h : grid.Adj x y) :
    cocycleDefect ω B x y = (ω ⟨s(x, y), h⟩ : ℝ) - B x y := by
  simp only [cocycleDefect, h, dite_true]

/-- The passage time between neighbours is at most the weight of the joining edge. -/
theorem passageTime_le_edgeWeight (ω : Config) {x y : ℤ × ℤ} (h : grid.Adj x y) :
    (passageTime ω x y : ℝ) ≤ (ω ⟨s(x, y), h⟩ : ℝ) := by
  have h1 := Glue.passageTime_le ω (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  rw [Glue.walkCost_cons] at h1
  have h2 : walkCost ω (SimpleGraph.Walk.nil : grid.Walk y y) = 0 := by simp [walkCost]
  rw [h2, add_zero] at h1
  exact_mod_cast h1

theorem cocycleDefect_nonneg {ω : Config} {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsDominated ω B)
    (x y : ℤ × ℤ) : 0 ≤ cocycleDefect ω B x y := by
  by_cases h : grid.Adj x y
  · rw [cocycleDefect_of_adj h]
    have h1 := (le_abs_self (B x y)).trans (hB x y)
    have h2 := passageTime_le_edgeWeight ω h
    linarith
  · simp only [cocycleDefect, h, dite_false, le_refl]

end AhlbergHoffman.A2.PartE
