/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common
public import AhlbergHoffman.A2.PartB.CornerFlux.Phase
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.R418.Rayb.Supporting

/-!
# The contour bigeodesic (deterministic core)

Two deterministic ingredients of the contour bigeodesic lemma: the liminf set of
the tight trajectories is the vertex set of one bigeodesic.

* `eventually_ne_of_tendsto_smul`: starting points with a nonzero drift eventually avoid any vertex.
* `isTightSuccessor_of_tightFor`: the steps of a ray tight for the cocycle are tight successors.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
open AhlbergHoffman AhlbergHoffman.A2

namespace AhlbergHoffman.A2.PartE

/-! ### Translation covariance and stabilization of the liminf set -/

/-- Starting points with nonzero drift along the negative direction eventually avoid any vertex. -/
theorem eventually_ne_of_tendsto_smul {x : ℤ → ℤ × ℤ} {w : Plane} (hw : w ≠ 0)
    (hdrift : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (x (-(n : ℤ)))) atTop (𝓝 w))
    (v : ℤ × ℤ) : ∀ᶠ N : ℕ in atTop, x (-(N : ℤ)) ≠ v := by
  have hc : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h4 : ∀ᶠ N : ℕ in atTop, ‖w‖ / 2 < ‖((N : ℝ))⁻¹ • toPlane (x (-(N : ℤ)))‖ :=
    hdrift.norm.eventually (lt_mem_nhds (by linarith))
  have h5 : ∀ᶠ N : ℕ in atTop, ‖toPlane v‖ < ‖w‖ / 2 * N := by
    have : Tendsto (fun N : ℕ => ‖w‖ / 2 * (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)
    exact this.eventually_gt_atTop _
  filter_upwards [h4, h5, eventually_gt_atTop 0] with N hN hN' hpos
  intro hxv
  rw [hxv, norm_smul] at hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hpos
  rw [norm_inv, Real.norm_natCast, inv_mul_eq_div, lt_div_iff₀ hNpos] at hN
  linarith

/-! ### Tight successors and the contour bigeodesic -/

theorem isTightSuccessor_of_tightFor {ω : Config} {b : ℤ × ℤ → ℤ × ℤ → ℝ} {g : ℕ → ℤ × ℤ}
    (hg : AhlbergHoffman.A2.PartB.CornerFlux.TightFor ω b g) (k : ℕ) :
    IsTightSuccessor ω b (g k) (g (k + 1)) := by
  obtain ⟨⟨-, hadj, hgeo⟩, htight⟩ := hg
  refine ⟨hadj k, ?_⟩
  have h := hgeo k 1
  change walkCost ω (raySegment g hadj k 1) = passageTime ω (g k) (g (k + 1)) at h
  have h' : (walkCost ω (raySegment g hadj k 1) : ℝ) = (passageTime ω (g k) (g (k + 1)) : ℝ) := by
    exact_mod_cast h
  rw [AhlbergHoffman.R418.Exist.walkCost_raySegment] at h'
  simp at h'
  rw [htight k, ← h']

end AhlbergHoffman.A2.PartE
