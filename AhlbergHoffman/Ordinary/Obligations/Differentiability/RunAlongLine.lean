/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Shape.Moments
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
import AhlbergHoffman.Ordinary.Obligations.Differentiability.RunAlongLineAuxWalks

/-!
# A run along a coordinate direction through cheapest bypasses

Source: Part I, Section 5 (the four routes of (F) for each remaining step; each detour stays within nine lattice steps of its base).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **A run along a coordinate direction through cheapest bypasses** (Part I, Section 5). For a site `y`, a unit coordinate
vector `e` and `m` steps there is a nearest-neighbour path from `y` to `y + m e` that stays within `ℓ¹`-distance `9` of
the run `y, y + e, …, y + m e` and whose cost is at most the sum, over the `m` unit steps, of the cheapest of the four
edge-disjoint bypass costs (`hCost` for horizontal steps, `vCost` for vertical steps, at the lower-left end of the step). -/
theorem exists_isLPath_run (ω : Config) (y e : ℤ × ℤ)
    (he : e = (1, 0) ∨ e = (-1, 0) ∨ e = (0, 1) ∨ e = (0, -1)) (m : ℕ) :
    ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 = y ∧ z l = y + m • e ∧
      (∀ i ≤ l, ∃ k ≤ m, |(z i).1 - (y + k • e).1| + |(z i).2 - (y + k • e).2| ≤ 9) ∧
      R413.segCost ω z 0 l ≤ ∑ k ∈ Finset.range m,
        if e.2 = 0 then (Shape.hCost ω (if 0 < e.1 + e.2 then y + k • e else y + (k + 1) • e) : ℝ)
        else (Shape.vCost ω (if 0 < e.1 + e.2 then y + k • e else y + (k + 1) • e) : ℝ) := by
  obtain ⟨W, hW, hc⟩ := RunAlongLineAux.exists_walk_run_sum ω y e he m
  refine ⟨W.getVert, W.length, fun k hk => W.adj_getVert_succ hk, W.getVert_zero, W.getVert_length,
    fun i _ => hW _ (W.getVert_mem_support i), ?_⟩
  rw [RunAlongLineAux.segCost_getVert]
  exact hc

end AhlbergHoffman.Ordinary
