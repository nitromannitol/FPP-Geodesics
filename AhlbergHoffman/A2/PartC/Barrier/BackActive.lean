/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.Back
public import AhlbergHoffman.A2.PartC.Barrier.EndIntervals
public import AhlbergHoffman.A2.PartC.WedgeAux.InnerCone
public import AhlbergHoffman.A2.PartC.WedgeAux.Partition

/-! # Back-wedge exclusion using a ray directed into the corner

The interior ray may replace the original back-wedge exterior reference. Its direction is
then separated from both boundary direction sets, so the first outer-cone estimate applies.
This deterministic implication includes configurations in the diamond and square geometries.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

theorem eventually_not_mem_back_wedge_of_interior_direction {ω : Config} (hω : IsMetricConfig ω)
    {Lm Lp Gm Gp E : ℕ → ℤ × ℤ}
    (hLm : Lm ∈ rays ω 0) (hLp : Lp ∈ rays ω 0)
    (hGm : Gm ∈ rays ω 0) (hGp : Gp ∈ rays ω 0) (hE : E ∈ rays ω 0)
    (hback : EndsCCW Lm Gm Lp) (hright : EndsCCW Gm Gp Lp) (hinner : EndsCCW Gm E Gp)
    {w : Plane} (hw : ‖w‖ = 1) (hmw : w ∉ dir Lm) (hpw : w ∉ dir Lp) (hEw : w ∈ dir E)
    {v : ℕ → ℤ × ℤ} (hesc : Tendsto (fun k => ‖toPlane (v k)‖) atTop atTop)
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 w)) :
    ∀ᶠ k in atTop, v k ∉ wedge Lp Lm Gm hω hLp hLm hGm (Or.inr hback) := by
  have hext : EndsCCW Lm E Lp := endsCCW_trans_right hω hLm hGm hE hLp hback
    (endsCCW_trans_left hω hGm hE hGp hLp hinner hright)
  have hne := R418.Sector.dir_nonempty (Glue.isRay_planar hω.1 hLp.2).tendsto_cofinite
  have havoid := eventually_not_mem_wedge_of_reference_dir hω hLp hLm hE hext
    (InnerCone.isCompact_dir Lp) (InnerCone.isCompact_dir Lm) hne hw hpw hmw hEw hesc hv
  rw [wedge_eq_of_exterior hω hLp hLm hGm hE hback hext]
  exact havoid

end AhlbergHoffman.A2.PartC.Barrier
