/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.RegularFlanks

/-! # Pathwise assembly for a regular endpoint -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

/-- When an endpoint canonical ray accumulates at `w`, it can itself be the exterior
reference for the back wedge. No ray strictly inside the corner interval is required. -/
theorem regular_eventually_corner_of_boundary_direction {ω : Config} (hω : IsMetricConfig ω)
    {Gm Gp Fm Fp : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {Nm Np Lm Lp : ℕ → ℤ × ℤ}
    (hGm : Gm ω 0 ∈ rays ω 0) (hGp : Gp ω 0 ∈ rays ω 0)
    (hFm : Fm ω 0 ∈ rays ω 0) (hFp : Fp ω 0 ∈ rays ω 0)
    (hNm : Nm ∈ rays ω 0) (hNp : Np ∈ rays ω 0)
    (hLm : Lm ∈ rays ω 0) (hLp : Lp ∈ rays ω 0)
    (hcorner : EndsCCW (Gp ω 0) Nm (Gm ω 0))
    (hleft : EndsCCW (Gm ω 0) Nm Lm) (hright : EndsCCW Lp Np (Gp ω 0))
    (hrel : EndsCCW (Gp ω 0) Lp Nm ∨ Lp = Nm)
    {w : Plane} (hw : ‖w‖ = 1) (hwm : w ∉ dir Lm) (hwp : w ∉ dir Lp)
    (hmid : w ∈ dir (Gm ω 0) ∨ w ∈ dir (Gp ω 0))
    {m R : ℕ} (hm : 1 ≤ m)
    (hbadm : ω ∉ canonicalPrefixBadEvent Gm m R) (hbadp : ω ∉ canonicalPrefixBadEvent Gp m R)
    (hbadFm : ω ∉ canonicalPrefixBadEvent Fm m R) (hbadFp : ω ∉ canonicalPrefixBadEvent Fp m R)
    (hsepm : ¬ AgreeUpTo Nm (Gm ω 0) m) (hsepp : ¬ AgreeUpTo Np (Gp ω 0) m)
    (hcasem : AgreeUpTo Lm (Gm ω 0) m ∨
      (Lm = Fm ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (Fm ω 0) g (Gm ω 0)))
    (hcasep : AgreeUpTo Lp (Gp ω 0) m ∨
      (Lp = Fp ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (Gp ω 0) g (Fp ω 0)))
    {u v : ℕ → ℤ × ℤ}
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop)
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 w)) :
    ∀ᶠ k in atTop, 0 ∈ geoSet ω (u k) (v k) →
      v k ∈ wedge (Gm ω 0) (Gp ω 0) Nm hω hGm hGp hNm (Or.inr hcorner) := by
  have hback : EndsCCW Lm (Gm ω 0) Lp := by
    rcases hrel with hrel | hrel
    · have hgmLp := endsCCW_trans_right hω hGm hGp hLp hNm hcorner.rotate.rotate hrel
      exact endsCCW_initial_of_chain hω hLm hGm hLp hNm hleft.rotate.rotate hgmLp
    · simpa only [hrel] using hleft.rotate.rotate
  have hbackP : EndsCCW Lm (Gp ω 0) Lp := by
    rcases hrel with hrel | hrel
    · have hgmLp := endsCCW_initial_of_chain hω hGm hGp hLp hNm hcorner.rotate.rotate hrel
      exact endsCCW_trans_right hω hLm hGm hGp hLp hback hgmLp
    · rw [hrel]
      exact endsCCW_trans_right hω hLm hGm hGp hNm hleft.rotate.rotate hcorner.rotate.rotate
  have hesc := tendsto_norm_of_supnorm (tendsto_atTop_mono (fun k => min_le_right _ _) huv)
  have hbackAvoid : ∀ᶠ k in atTop,
      v k ∉ wedge Lp Lm (Gm ω 0) hω hLp hLm hGm (Or.inr hback) := by
    rcases hmid with hmid | hmid
    · exact eventually_not_mem_wedge_of_reference_dir hω hLp hLm hGm hback
        (InnerCone.isCompact_dir Lp) (InnerCone.isCompact_dir Lm)
        (R418.Sector.dir_nonempty (Glue.isRay_planar hω.1 hLp.2).tendsto_cofinite)
        hw hwp hwm hmid hesc hv
    · rw [wedge_eq_of_exterior hω hLp hLm hGm hGp hback hbackP]
      exact eventually_not_mem_wedge_of_reference_dir hω hLp hLm hGp hbackP
        (InnerCone.isCompact_dir Lp) (InnerCone.isCompact_dir Lm)
        (R418.Sector.dir_nonempty (Glue.isRay_planar hω.1 hLp.2).tendsto_cofinite)
        hw hwp hwm hmid hesc hv
  have hleftAvoid := regular_eventually_exclude_left_flank hω hGm hFm hNm hLm hleft hm
    hbadm hbadFm hsepm hcasem huv
  have hrightAvoid := regular_eventually_exclude_right_flank hω hGp hFp hNp hLp hright hm
    hbadp hbadFp hsepp hcasep huv
  filter_upwards [hbackAvoid, hleftAvoid, hrightAvoid] with k hb hl hr hthrough
  rcases mem_four_wedges hω hLm hGm hGp hLp hNm hNm hNp hGm hleft hcorner hright hback (v k)
    with hmem | hmem | hmem | hmem
  · exact False.elim (hl hthrough hmem)
  · exact hmem
  · exact False.elim (hr hthrough hmem)
  · exact False.elim (hb hmem)

/-- For a singleton support, either the canonical ray accumulates at `w`, or its connected
direction set lies on one side of `w`. In the latter case the opposite flank contains `v k`. -/
theorem regular_eventually_not_midpoint_singleton {ω : Config} (hω : IsMetricConfig ω)
    {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} {w : Plane} (hw : w ∈ contactArc μ r)
    {G Fm Fp : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {N Lm Lp : ℕ → ℤ × ℤ}
    (hG : G ω 0 ∈ rays ω 0) (hFm : Fm ω 0 ∈ rays ω 0) (hFp : Fp ω 0 ∈ rays ω 0)
    (hN : N ∈ rays ω 0) (hLm : Lm ∈ rays ω 0) (hLp : Lp ∈ rays ω 0)
    (hleft : EndsCCW (G ω 0) N Lm) (hright : EndsCCW Lp N (G ω 0))
    (hGdir : dir (G ω 0) ⊆ contactArc μ r)
    (hwm : w ∉ dir Lm) (hwp : w ∉ dir Lp)
    (hdirM : ∀ a ∈ dir Lm, 0 ≤ PartA.complexDet (PartA.planeToComplex a) (PartA.planeToComplex w))
    (hdirP : ∀ b ∈ dir Lp, 0 ≤ PartA.complexDet (PartA.planeToComplex w) (PartA.planeToComplex b))
    {m R : ℕ} (hm : 1 ≤ m)
    (hbad : ω ∉ canonicalPrefixBadEvent G m R)
    (hbadFm : ω ∉ canonicalPrefixBadEvent Fm m R)
    (hbadFp : ω ∉ canonicalPrefixBadEvent Fp m R)
    (hsep : ¬ AgreeUpTo N (G ω 0) m)
    (hcasem : AgreeUpTo Lm (G ω 0) m ∨
      (Lm = Fm ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (Fm ω 0) g (G ω 0)))
    (hcasep : AgreeUpTo Lp (G ω 0) m ∨
      (Lp = Fp ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (G ω 0) g (Fp ω 0)))
    {u v : ℕ → ℤ × ℤ}
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop)
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 w)) :
    ∀ᶠ k in atTop, 0 ∉ geoSet ω (u k) (v k) := by
  have hback : EndsCCW Lm (G ω 0) Lp :=
    endsCCW_initial_of_chain hω hLm hG hLp hN hleft.rotate.rotate hright.rotate.rotate
  by_cases hwG : w ∈ dir (G ω 0)
  · exact eventually_not_midpoint_of_singleton_prefix_exclusion hω hG hFm hFp hN hN
      hLm hLp hback hleft hright hw.1 hwm hwp (Or.inl hwG) hm hbad hbadFm hbadFp
      hsep hsep hcasem hcasep huv hv
  have hconnected := (PartA.dir_nonempty_isCompact_isConnected_of_planar_ray
    (Glue.isRay_planar hω.1 hG.2)).2.2
  have hesc := tendsto_norm_of_supnorm (tendsto_atTop_mono (fun k => min_le_right _ _) huv)
  rcases regular_connected_contacts_one_side hw hconnected hGdir hwG with hcw | hccw
  · have horder : ∀ a ∈ dir (G ω 0), ∀ b ∈ dir Lp,
        ArgCCW (InnerCone.complexOfPlane a) (InnerCone.complexOfPlane w)
          (InnerCone.complexOfPlane b) := by
      intro a ha b hb
      exact regular_argCCW_of_det ha.1 hw.1 hb.1 (hcw a ha) (hdirP b hb)
        (fun he => hwp (he.symm ▸ hb))
    have hmem := eventually_mem_wedge_of_ccw_direction hω hG hLp hN hright hwG hwp horder hesc hv
    have hexcl := regular_eventually_exclude_right_flank hω hG hFp hN hLp hright hm
      hbad hbadFp hsep hcasep huv
    filter_upwards [hmem, hexcl] with k hk he hthrough
    exact he hthrough hk
  · have horder : ∀ a ∈ dir Lm, ∀ b ∈ dir (G ω 0),
        ArgCCW (InnerCone.complexOfPlane a) (InnerCone.complexOfPlane w)
          (InnerCone.complexOfPlane b) := by
      intro a ha b hb
      exact regular_argCCW_of_det_right ha.1 hw.1 hb.1 (hdirM a ha) (hccw b hb)
        (fun he => hwm (he ▸ ha))
    have hmem := eventually_mem_wedge_of_ccw_direction hω hLm hG hN hleft hwm hwG horder hesc hv
    have hexcl := regular_eventually_exclude_left_flank hω hG hFm hN hLm hleft hm
      hbad hbadFm hsep hcasem huv
    filter_upwards [hmem, hexcl] with k hk he hthrough
    exact he hthrough hk

end AhlbergHoffman.A2.PartC.Barrier
