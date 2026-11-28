/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Neighborhood
public import AhlbergHoffman.A2.PartC.Barrier.Measurable
public import AhlbergHoffman.A2.PartC.Barrier.Probability

/-! # Excluding an escaping sequence by circular separation

This is the ordinary back-wedge alternative of the exterior-exclusion argument. Its
directional hypothesis is about the two boundary rays, with the order reversed from the
wedge order. The exterior reference need not have a direction separated from the boundary
direction sets.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

/-- Strict circular separation at the limiting direction excludes an escaping endpoint
sequence from the wedge eventually. -/
theorem eventually_not_mem_wedge_of_ccw_direction {ω : Config} (hω : IsMetricConfig ω)
    {Rm Rp E : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω 0) (hRp : Rp ∈ rays ω 0)
    (hE : E ∈ rays ω 0) (hext : EndsCCW Rp E Rm) {w : Plane}
    (hmw : w ∉ dir Rm) (hpw : w ∉ dir Rp)
    (hsep : ∀ a ∈ dir Rm, ∀ b ∈ dir Rp,
      ArgCCW ⟨b 0, b 1⟩ ⟨w 0, w 1⟩ ⟨a 0, a 1⟩)
    {v : ℕ → ℤ × ℤ} (hesc : Tendsto (fun k => ‖toPlane (v k)‖) atTop atTop)
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 w)) :
    ∀ᶠ k in atTop, v k ∉ wedge Rm Rp E hω hRm hRp hE (Or.inr hext) := by
  obtain ⟨U, R, hU, hwU, hexclude⟩ := OuterConeArcs.exists_exclusion_neighborhood
    hω hRm hRp hE hext hmw hpw (by
      simpa only [InnerCone.complexOfPlane_apply] using hsep)
  filter_upwards [hesc.eventually_gt_atTop R, hv.eventually (hU.mem_nhds hwU)] with k hk hkU
  exact hexclude (v k) hk hkU

end AhlbergHoffman.A2.PartC.Barrier
