/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Diamond
public import AhlbergHoffman.A2.Core.Wedge
public import Mathlib.Topology.Connected.Basic

/-!
# Backward half-line avoidance in the diamond case

Step of the late-witness lemma. If an embedded reference
edge meets the source's backward half-line, its first endpoint is either in
the excluded annulus or outside the eventual southeast cone. The alternatives
are taken at the endpoint, including edges near the outer annulus boundary.
The cone and scale cutoffs are explicit deterministic premises.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.Late

private theorem norm_toPlane_sub_of_adj {u v : ℤ × ℤ} (huv : grid.Adj u v) :
    ‖toPlane v - toPlane u‖ = 1 := by
  have he : ‖toPlane v - toPlane u‖ ^ 2 = 1 := by
    rw [Convex.norm_sq_eq]
    simp only [PiLp.sub_apply, toPlane, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases Shape.grid_adj_iff.mp huv with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals
      have hh0 := congrArg (fun z : ℤ => (z : ℝ)) h0
      have hh1 := congrArg (fun z : ℤ => (z : ℝ)) h1
      push_cast at hh0 hh1
      simp only [hh0, hh1, sub_self]
      norm_num
  nlinarith only [he, norm_nonneg (toPlane v - toPlane u)]

/-- Every point of an embedded unit edge is within distance one of its first endpoint. -/
theorem dist_le_one_of_mem_adj_segment {u v : ℤ × ℤ} (huv : grid.Adj u v)
    {p : Plane} (hp : p ∈ segment ℝ (toPlane u) (toPlane v)) :
    dist p (toPlane u) ≤ 1 := by
  rw [segment_eq_image'] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  rw [dist_eq_norm, show toPlane u + t • (toPlane v - toPlane u) - toPlane u =
    t • (toPlane v - toPlane u) by abel, norm_smul, norm_toPlane_sub_of_adj huv,
    Real.norm_eq_abs, mul_one, abs_of_nonneg ht.1]
  exact ht.2

end AhlbergHoffman.A2.PartB.Late
