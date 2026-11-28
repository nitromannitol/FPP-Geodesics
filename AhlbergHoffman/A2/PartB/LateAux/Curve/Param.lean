/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Wedge
public import Mathlib.Topology.Connected.Basic
public import AhlbergHoffman.A2.PartB.LateAux.DiamondHalfLine
public import AhlbergHoffman.A2.PartC.WedgeAux.Cone
public import Mathlib.Analysis.Normed.Module.Ray

/-! # Continuous parametrization of an embedded simple lattice ray -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartB.Late

theorem norm_toPlane_sub_of_grid_adj {a b : ℤ × ℤ} (h : grid.Adj a b) :
    ‖toPlane b - toPlane a‖ = 1 := by
  have he : ‖toPlane b - toPlane a‖ ^ 2 = 1 := by
    rw [Convex.norm_sq_eq]
    simp only [PiLp.sub_apply, toPlane, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases Shape.grid_adj_iff.mp h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    all_goals
      have hc₀ := congrArg (fun z : ℤ => (z : ℝ)) h₀
      have hc₁ := congrArg (fun z : ℤ => (z : ℝ)) h₁
      push_cast at hc₀ hc₁
      simp only [hc₀, hc₁, sub_self]
      norm_num
  nlinarith only [he, norm_nonneg (toPlane b - toPlane a)]

end AhlbergHoffman.A2.PartB.Late
