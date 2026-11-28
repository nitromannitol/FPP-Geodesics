/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.BackActive
public import AhlbergHoffman.A2.PartC.Barrier.Partition
public import AhlbergHoffman.A2.PartC.Barrier.Flanks
public import AhlbergHoffman.Infra.Shape.Norm

/-! # Deterministic exterior exclusion after the prefix cutoffs are fixed -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

theorem tendsto_norm_of_supnorm {v : ℕ → ℤ × ℤ}
    (hv : Tendsto (fun k => max |(v k).1| |(v k).2|) atTop atTop) :
    Tendsto (fun k => ‖toPlane (v k)‖) atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [hv.eventually_ge_atTop (⌈R⌉ : ℤ)] with k hk
  have hcast : (⌈R⌉ : ℝ) ≤ (max |(v k).1| |(v k).2| : ℤ) := by exact_mod_cast hk
  have hnorm : ((max |(v k).1| |(v k).2| : ℤ) : ℝ) ≤ ‖toPlane (v k)‖ := by
    simpa only [Int.cast_max, Int.cast_abs] using
      max_le (Shape.abs_fst_le_norm_toPlane (v k)) (Shape.abs_snd_le_norm_toPlane (v k))
  exact (Int.le_ceil R).trans (hcast.trans hnorm)

/-- Once the four canonical-prefix events and the two reference-prefix events have been
excluded, each flank is treated by its common stem or its empty interval, and the remaining
back wedge is eventually avoided. The conclusion is pointwise in the configuration. -/
theorem eventually_mem_corner_of_prefix_exclusion {ω : Config} (hω : IsMetricConfig ω)
    {Gm Gp Fm Fp : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {Nm Np Lm Lp E : ℕ → ℤ × ℤ}
    (hGm : Gm ω 0 ∈ rays ω 0) (hGp : Gp ω 0 ∈ rays ω 0)
    (hFm : Fm ω 0 ∈ rays ω 0) (hFp : Fp ω 0 ∈ rays ω 0)
    (hNm : Nm ∈ rays ω 0) (hNp : Np ∈ rays ω 0)
    (hLm : Lm ∈ rays ω 0) (hLp : Lp ∈ rays ω 0) (hE : E ∈ rays ω 0)
    (hcorner : EndsCCW (Gp ω 0) Nm (Gm ω 0))
    (hleft : EndsCCW (Gm ω 0) Nm Lm) (hright : EndsCCW Lp Np (Gp ω 0))
    (hrel : EndsCCW (Gp ω 0) Lp Nm ∨ Lp = Nm)
    (hinner : EndsCCW (Gm ω 0) E (Gp ω 0))
    {w : Plane} (hw : ‖w‖ = 1) (hwm : w ∉ dir Lm) (hwp : w ∉ dir Lp) (hwE : w ∈ dir E)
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
  have hfar (K : ℕ) : ∀ᶠ k in atTop,
      (K : ℤ) ≤ max |(u k).1| |(u k).2| ∧ (K : ℤ) ≤ max |(v k).1| |(v k).2| := by
    filter_upwards [huv.eventually_ge_atTop (K : ℤ)] with k hk
    exact le_min_iff.mp hk
  have hback : EndsCCW Lm (Gm ω 0) Lp := by
    rcases hrel with hrel | hrel
    · have hgmLp := endsCCW_trans_right hω hGm hGp hLp hNm hcorner.rotate.rotate hrel
      exact endsCCW_initial_of_chain hω hLm hGm hLp hNm hleft.rotate.rotate hgmLp
    · simpa only [hrel] using hleft.rotate.rotate
  have hgmGpLp : EndsCCW (Gm ω 0) (Gp ω 0) Lp := by
    rcases hrel with hrel | hrel
    · exact endsCCW_initial_of_chain hω hGm hGp hLp hNm hcorner.rotate.rotate hrel
    · simpa only [hrel] using hcorner.rotate.rotate
  have hvesc := tendsto_atTop_mono (fun k => min_le_right _ _ ) huv
  have hbackAvoid := eventually_not_mem_back_wedge_of_interior_direction hω hLm hLp
    hGm hGp hE hback hgmGpLp hinner hw hwm hwp hwE (tendsto_norm_of_supnorm hvesc) hv
  have hleftAvoid : ∀ᶠ k in atTop, 0 ∈ geoSet ω (u k) (v k) →
      v k ∉ wedge Lm (Gm ω 0) Nm hω hLm hGm hNm (Or.inr hleft) := by
    rcases hcasem with hstem | ⟨heq, hempty⟩
    · filter_upwards [hfar R, hfar m] with k hk hkm hthrough hmem
      apply hbadm
      exact mem_prefixBadEvent_of_stem hω hLm hGm hNm (Or.inr hleft) hm hstem
        (fun h => hsepm (fun i hi => (h i hi).trans (hstem i hi))) hstem
        hk.1 hk.2 hkm.2 hthrough hmem
    · have hext : EndsCCW (Gm ω 0) Nm (Fm ω 0) := by simpa only [heq] using hleft
      obtain ⟨K, hK⟩ := exists_prefixBadEvent_of_empty (Gm := Fm) (Gp := Gm)
        hω hFm hGm hNm hext hempty hm R
      filter_upwards [hfar R, hfar K] with k hk hkK hthrough hmem
      have hmem' : v k ∈ wedge (Fm ω 0) (Gm ω 0) Nm hω hFm hGm hNm (Or.inr hext) := by
        rw [← wedge_eq_of_boundary_eq hω hLm hFm hGm hGm hNm heq rfl hleft hext]
        exact hmem
      rcases hK (u k) (v k) hk.1 hk.2 hkK.2 hthrough hmem' with h | h
      · exact hbadFm h
      · exact hbadm h
  have hrightAvoid : ∀ᶠ k in atTop, 0 ∈ geoSet ω (u k) (v k) →
      v k ∉ wedge (Gp ω 0) Lp Np hω hGp hLp hNp (Or.inr hright) := by
    rcases hcasep with hstem | ⟨heq, hempty⟩
    · filter_upwards [hfar R, hfar m] with k hk hkm hthrough hmem
      apply hbadp
      exact mem_prefixBadEvent_of_stem hω hGp hLp hNp (Or.inr hright) hm
        (fun i hi => (hstem i hi).symm) hsepp (fun _ _ => rfl)
        hk.1 hk.2 hkm.2 hthrough hmem
    · have hext : EndsCCW (Fp ω 0) Np (Gp ω 0) := by simpa only [heq] using hright
      obtain ⟨K, hK⟩ := exists_prefixBadEvent_of_empty (Gm := Gp) (Gp := Fp)
        hω hGp hFp hNp hext hempty hm R
      filter_upwards [hfar R, hfar K] with k hk hkK hthrough hmem
      have hmem' : v k ∈ wedge (Gp ω 0) (Fp ω 0) Np hω hGp hFp hNp (Or.inr hext) := by
        rw [← wedge_eq_of_boundary_eq hω hGp hGp hLp hFp hNp rfl heq hright hext]
        exact hmem
      rcases hK (u k) (v k) hk.1 hk.2 hkK.2 hthrough hmem' with h | h
      · exact hbadp h
      · exact hbadFp h
  filter_upwards [hbackAvoid, hleftAvoid, hrightAvoid] with k hb hl hr hthrough
  rcases mem_four_wedges hω hLm hGm hGp hLp hNm hNm hNp hGm hleft hcorner hright hback (v k)
    with hmem | hmem | hmem | hmem
  · exact False.elim (hl hthrough hmem)
  · exact hmem
  · exact False.elim (hr hthrough hmem)
  · exact False.elim (hb hmem)

end AhlbergHoffman.A2.PartC.Barrier
