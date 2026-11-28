/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.Exclusion
public import AhlbergHoffman.A2.PartC.Barrier.BackArcs

/-! # The partition at a singleton supporting functional

There are three wedges: two flanks sharing the same canonical ray and the back wedge.
Each flank can use its own exterior reference, and no corner wedge is introduced.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

/-- The two flanks and the back wedge cover the lattice even when the flank exterior
references differ. -/
theorem mem_three_wedges {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b c Eab Ebc : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hc : c ∈ rays ω x)
    (hEab : Eab ∈ rays ω x) (hEbc : Ebc ∈ rays ω x)
    (habc : EndsCCW a b c) (hab : EndsCCW b Eab a) (hbc : EndsCCW c Ebc b)
    (z : ℤ × ℤ) :
    z ∈ wedge a b Eab hω ha hb hEab (Or.inr hab) ∨
      z ∈ wedge b c Ebc hω hb hc hEbc (Or.inr hbc) ∨
      z ∈ wedge c a b hω hc ha hb (Or.inr habc) := by
  have hz : z ∈ wedge a b c hω ha hb hc (Or.inr habc.rotate) ∪
      wedge b c a hω hb hc ha (Or.inr habc.rotate.rotate) ∪
      wedge c a b hω hc ha hb (Or.inr habc) := by
    rw [three_wedges_cover hω ha hb hc habc]
    exact mem_univ z
  rw [wedge_eq_of_exterior hω ha hb hc hEab habc.rotate hab,
    wedge_eq_of_exterior hω hb hc ha hEbc habc.rotate.rotate hbc] at hz
  rcases hz with (hz | hz) | hz
  · exact Or.inl hz
  · exact Or.inr (Or.inl hz)
  · exact Or.inr (Or.inr hz)

/-- The singleton-support partition yields eventual midpoint exclusion after prefix
cutoffs, provided the back wedge has either a separated reference direction or strict
circular separation at the limiting direction. The latter is the second outer-cone alternative. -/
theorem eventually_not_midpoint_of_singleton_prefix_exclusion {ω : Config} (hω : IsMetricConfig ω)
    {G Fm Fp : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {Nm Np Lm Lp : ℕ → ℤ × ℤ}
    (hG : G ω 0 ∈ rays ω 0) (hFm : Fm ω 0 ∈ rays ω 0) (hFp : Fp ω 0 ∈ rays ω 0)
    (hNm : Nm ∈ rays ω 0) (hNp : Np ∈ rays ω 0)
    (hLm : Lm ∈ rays ω 0) (hLp : Lp ∈ rays ω 0)
    (hback : EndsCCW Lm (G ω 0) Lp)
    (hleft : EndsCCW (G ω 0) Nm Lm) (hright : EndsCCW Lp Np (G ω 0))
    {w : Plane} (hw : ‖w‖ = 1) (hwm : w ∉ dir Lm) (hwp : w ∉ dir Lp)
    (hdir : w ∈ dir (G ω 0) ∨ ∀ a ∈ dir Lp, ∀ b ∈ dir Lm,
      ArgCCW ⟨b 0, b 1⟩ ⟨w 0, w 1⟩ ⟨a 0, a 1⟩)
    {m R : ℕ} (hm : 1 ≤ m)
    (hbad : ω ∉ canonicalPrefixBadEvent G m R)
    (hbadFm : ω ∉ canonicalPrefixBadEvent Fm m R)
    (hbadFp : ω ∉ canonicalPrefixBadEvent Fp m R)
    (hsepm : ¬ AgreeUpTo Nm (G ω 0) m) (hsepp : ¬ AgreeUpTo Np (G ω 0) m)
    (hcasem : AgreeUpTo Lm (G ω 0) m ∨
      (Lm = Fm ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (Fm ω 0) g (G ω 0)))
    (hcasep : AgreeUpTo Lp (G ω 0) m ∨
      (Lp = Fp ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (G ω 0) g (Fp ω 0)))
    {u v : ℕ → ℤ × ℤ}
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop)
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 w)) :
    ∀ᶠ k in atTop, 0 ∉ geoSet ω (u k) (v k) := by
  have hfar (K : ℕ) : ∀ᶠ k in atTop,
      (K : ℤ) ≤ max |(u k).1| |(u k).2| ∧ (K : ℤ) ≤ max |(v k).1| |(v k).2| := by
    filter_upwards [huv.eventually_ge_atTop (K : ℤ)] with k hk
    exact le_min_iff.mp hk
  have hvesc := tendsto_norm_of_supnorm
    (tendsto_atTop_mono (fun k => min_le_right _ _) huv)
  have hbackAvoid : ∀ᶠ k in atTop,
      v k ∉ wedge Lp Lm (G ω 0) hω hLp hLm hG (Or.inr hback) := by
    rcases hdir with hdir | hdir
    · exact eventually_not_mem_wedge_of_reference_dir hω hLp hLm hG hback
        (InnerCone.isCompact_dir Lp) (InnerCone.isCompact_dir Lm)
        (R418.Sector.dir_nonempty (Glue.isRay_planar hω.1 hLp.2).tendsto_cofinite)
        hw hwp hwm hdir hvesc hv
    · exact eventually_not_mem_wedge_of_ccw_direction hω hLp hLm hG hback
        hwp hwm hdir hvesc hv
  have hleftAvoid : ∀ᶠ k in atTop, 0 ∈ geoSet ω (u k) (v k) →
      v k ∉ wedge Lm (G ω 0) Nm hω hLm hG hNm (Or.inr hleft) := by
    rcases hcasem with hstem | ⟨heq, hempty⟩
    · filter_upwards [hfar R, hfar m] with k hk hkm hthrough hmem
      apply hbad
      exact mem_prefixBadEvent_of_stem hω hLm hG hNm (Or.inr hleft) hm hstem
        (fun h => hsepm (fun i hi => (h i hi).trans (hstem i hi))) hstem
        hk.1 hk.2 hkm.2 hthrough hmem
    · have hext : EndsCCW (G ω 0) Nm (Fm ω 0) := by simpa only [heq] using hleft
      obtain ⟨K, hK⟩ := exists_prefixBadEvent_of_empty (Gm := Fm) (Gp := G)
        hω hFm hG hNm hext hempty hm R
      filter_upwards [hfar R, hfar K] with k hk hkK hthrough hmem
      have hmem' : v k ∈ wedge (Fm ω 0) (G ω 0) Nm hω hFm hG hNm (Or.inr hext) := by
        rw [← wedge_eq_of_boundary_eq hω hLm hFm hG hG hNm heq rfl hleft hext]
        exact hmem
      rcases hK (u k) (v k) hk.1 hk.2 hkK.2 hthrough hmem' with h | h
      · exact hbadFm h
      · exact hbad h
  have hrightAvoid : ∀ᶠ k in atTop, 0 ∈ geoSet ω (u k) (v k) →
      v k ∉ wedge (G ω 0) Lp Np hω hG hLp hNp (Or.inr hright) := by
    rcases hcasep with hstem | ⟨heq, hempty⟩
    · filter_upwards [hfar R, hfar m] with k hk hkm hthrough hmem
      apply hbad
      exact mem_prefixBadEvent_of_stem hω hG hLp hNp (Or.inr hright) hm
        (fun i hi => (hstem i hi).symm) hsepp (fun _ _ => rfl)
        hk.1 hk.2 hkm.2 hthrough hmem
    · have hext : EndsCCW (Fp ω 0) Np (G ω 0) := by simpa only [heq] using hright
      obtain ⟨K, hK⟩ := exists_prefixBadEvent_of_empty (Gm := G) (Gp := Fp)
        hω hG hFp hNp hext hempty hm R
      filter_upwards [hfar R, hfar K] with k hk hkK hthrough hmem
      have hmem' : v k ∈ wedge (G ω 0) (Fp ω 0) Np hω hG hFp hNp (Or.inr hext) := by
        rw [← wedge_eq_of_boundary_eq hω hG hG hLp hFp hNp rfl heq hright hext]
        exact hmem
      rcases hK (u k) (v k) hk.1 hk.2 hkK.2 hthrough hmem' with h | h
      · exact hbad h
      · exact hbadFp h
  filter_upwards [hleftAvoid, hrightAvoid, hbackAvoid] with k hl hr hb hthrough
  rcases mem_three_wedges hω hLm hG hLp hNm hNp hback hleft hright (v k)
    with hmem | hmem | hmem
  · exact hl hthrough hmem
  · exact hr hthrough hmem
  · exact hb hmem

end AhlbergHoffman.A2.PartC.Barrier
