/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Neighborhood
public import AhlbergHoffman.A2.PartC.Barrier.Exclusion

/-! # Inner directional cones without a condition on the exterior reference's directions -/

@[expose] public section

open Set Filter AhlbergHoffman.Planar
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

open OuterConeArcs

/-- Strict separation of the two boundary direction sets around `w` puts every escaping
sequence with direction `w` in the wedge. The exterior ray only specifies the end order. -/
theorem eventually_mem_wedge_of_ccw_direction {ω : Config} (hω : IsMetricConfig ω)
    {Rm Rp E : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω 0) (hRp : Rp ∈ rays ω 0)
    (hE : E ∈ rays ω 0) (hext : EndsCCW Rp E Rm) {w : Plane}
    (hmw : w ∉ dir Rm) (hpw : w ∉ dir Rp)
    (hsep : ∀ a ∈ dir Rm, ∀ b ∈ dir Rp,
      ArgCCW (InnerCone.complexOfPlane a) (InnerCone.complexOfPlane w)
        (InnerCone.complexOfPlane b))
    {v : ℕ → ℤ × ℤ} (hesc : Tendsto (fun k => ‖toPlane (v k)‖) atTop atTop)
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 w)) :
    ∀ᶠ k in atTop, v k ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext) := by
  obtain ⟨η, hη, K, horder⟩ := OuterConeArcs.exists_separated_neighborhood hω hRp hRm
    (fun b hb a ha => hsep a ha b hb)
  obtain ⟨δm, hδm, Bm, hBm⟩ := OuterConeArcs.exists_raySegments_gap hω hRm hmw
  obtain ⟨δp, hδp, Bp, hBp⟩ := OuterConeArcs.exists_raySegments_gap hω hRp hpw
  let ε := min η (min (2 * δm) (2 * δp))
  have hε : 0 < ε := lt_min hη (lt_min (by positivity) (by positivity))
  let B := max Bm Bp
  have hgap : ∀ p ∈ raySegments Rm ∪ raySegments Rp, B < ‖p‖ →
      ε / 2 ≤ dist (normalize p) w := by
    intro p hp hfar
    rcases hp with hp | hp
    · have hh := hBm p hp ((le_max_left _ _).trans_lt hfar)
      have he : ε ≤ 2 * δm := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [hh, he]
    · have hh := hBp p hp ((le_max_right _ _).trans_lt hfar)
      have he : ε ≤ 2 * δp := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [hh, he]
  have hne : Rm ≠ Rp := hext.left_ne_right.symm
  filter_upwards [hesc.eventually_gt_atTop (max (B + 2) (16 / ε + 2)),
    hv.eventually (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by positivity : 0 < ε / 8)))] with k hk hkdir
  apply (mem_wedge_iff_of_endsCCW hω hRm hRp hE hext (v k)).mpr
  by_cases hm : v k ∈ range Rm
  · exact Or.inl hm
  by_cases hp : v k ∈ range Rp
  · exact Or.inr (Or.inl hp)
  have hnot : ¬ IsLeftOf (lineOfRays Rm Rp) (v k) :=
    OuterConeArcs.not_isLeftOf_of_radial_gap hω hRm hRp hne hε
      (fun i hi j hj d hd => horder j hj i hi d
        (Metric.ball_subset_ball (min_le_left _ _) hd)) hgap hk hkdir
  have hline : IsLine squareLattice (lineOfRays Rm Rp) :=
    isLine_lineOfRays (Glue.isRay_planar hω.1 hRm.2) (Glue.isRay_planar hω.1 hRp.2)
      (hRm.1.trans hRp.1.symm) (Glue.treeLike_of_mem_rays hω.2.2 hRm hRp) hne
  have hoff : v k ∉ range (lineOfRays Rm Rp) := by
    intro hz
    rcases mem_range_lineOfRays hz with ⟨i, -, hi⟩ | ⟨i, -, hi⟩
    · exact hm ⟨i, hi.symm⟩
    · exact hp ⟨i, hi.symm⟩
  exact Or.inr (Or.inr ((isLeftOf_or_isRightOf hline hoff).resolve_left hnot))

end AhlbergHoffman.A2.PartC.Barrier
