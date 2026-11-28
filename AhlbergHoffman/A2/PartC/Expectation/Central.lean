/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.InnerOrder
public import AhlbergHoffman.A2.PartC.Barrier.Flanks

/-! # Excluding the two inner minor wedges after fixing prefixes

On the canonical corner wedge, only the central inner wedge remains
after the common-prefix and empty-gap alternatives are excluded. The
finite endpoint escape is used after all depths and indices are fixed.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem expectation_eventually_mem_main_of_prefix_exclusion {ω : Config}
    (hω : IsMetricConfig ω)
    {Gm Gp Fm Fp : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {Km Kp E : ℕ → ℤ × ℤ}
    (hGm : Gm ω 0 ∈ rays ω 0) (hGp : Gp ω 0 ∈ rays ω 0)
    (hFm : Fm ω 0 ∈ rays ω 0) (hFp : Fp ω 0 ∈ rays ω 0)
    (hKm : Km ∈ rays ω 0) (hKp : Kp ∈ rays ω 0) (hE : E ∈ rays ω 0)
    (hcorner : EndsCCW (Gp ω 0) E (Gm ω 0))
    (horder : EndsCCW (Gm ω 0) Km Kp) (horder' : EndsCCW (Gm ω 0) Kp (Gp ω 0))
    {m R : ℕ} (hm : 1 ≤ m)
    (hbadm : ω ∉ canonicalPrefixBadEvent Gm m R)
    (hbadp : ω ∉ canonicalPrefixBadEvent Gp m R)
    (hbadFm : ω ∉ canonicalPrefixBadEvent Fm m R)
    (hbadFp : ω ∉ canonicalPrefixBadEvent Fp m R)
    (hsepm : ¬ AgreeUpTo E (Gm ω 0) m) (hsepp : ¬ AgreeUpTo E (Gp ω 0) m)
    (hcasem : AgreeUpTo Km (Gm ω 0) m ∨
      (Km = Fm ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (Gm ω 0) g (Fm ω 0)))
    (hcasep : AgreeUpTo Kp (Gp ω 0) m ∨
      (Kp = Fp ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (Fp ω 0) g (Gp ω 0)))
    {u v : ℕ → ℤ × ℤ}
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop) :
    ∃ hext : EndsCCW Kp E Km,
      ∀ᶠ k in atTop, 0 ∈ geoSet ω (u k) (v k) →
        v k ∈ wedge (Gm ω 0) (Gp ω 0) E hω hGm hGp hE (Or.inr hcorner) →
        v k ∈ wedge Km Kp E hω hKm hKp hE (Or.inr hext) := by
  have hGmKmGp := Barrier.endsCCW_trans_left hω hGm hKm hKp hGp horder horder'
  have hl := (Barrier.endsCCW_exterior_of_between hω hGm hKm hGp hE hGmKmGp hcorner).2
  have hr := (Barrier.endsCCW_exterior_of_between hω hGm hKp hGp hE horder' hcorner).1
  have hmidleft := (Barrier.endsCCW_exterior_of_between hω hGm hKp hGp hE horder' hcorner).2
  have hmid := (Barrier.endsCCW_exterior_of_between hω hGm hKm hKp hE horder hmidleft).1
  have hfar (K : ℕ) : ∀ᶠ k in atTop,
      (K : ℤ) ≤ max |(u k).1| |(u k).2| ∧ (K : ℤ) ≤ max |(v k).1| |(v k).2| := by
    filter_upwards [huv.eventually_ge_atTop (K : ℤ)] with k hk
    exact le_min_iff.mp hk
  have hleftAvoid : ∀ᶠ k in atTop, 0 ∈ geoSet ω (u k) (v k) →
      v k ∉ wedge (Gm ω 0) Km E hω hGm hKm hE (Or.inr hl) := by
    rcases hcasem with hstem | ⟨heq, hempty⟩
    · filter_upwards [hfar R, hfar m] with k hk hkm hthrough hmem
      apply hbadm
      exact Barrier.mem_prefixBadEvent_of_stem hω hGm hKm hE (Or.inr hl) hm
        (fun i hi => (hstem i hi).symm) hsepm (fun _ _ => rfl)
        hk.1 hk.2 hkm.2 hthrough hmem
    · have hext : EndsCCW (Fm ω 0) E (Gm ω 0) := by simpa only [heq] using hl
      obtain ⟨K, hK⟩ := Barrier.exists_prefixBadEvent_of_empty (Gm := Gm) (Gp := Fm)
        hω hGm hFm hE hext hempty hm R
      filter_upwards [hfar R, hfar K] with k hk hkK hthrough hmem
      have hmem' : v k ∈ wedge (Gm ω 0) (Fm ω 0) E hω hGm hFm hE (Or.inr hext) := by
        rw [← wedge_eq_of_boundary_eq hω hGm hGm hKm hFm hE rfl heq hl hext]
        exact hmem
      rcases hK (u k) (v k) hk.1 hk.2 hkK.2 hthrough hmem' with h | h
      · exact hbadm h
      · exact hbadFm h
  have hrightAvoid : ∀ᶠ k in atTop, 0 ∈ geoSet ω (u k) (v k) →
      v k ∉ wedge Kp (Gp ω 0) E hω hKp hGp hE (Or.inr hr) := by
    rcases hcasep with hstem | ⟨heq, hempty⟩
    · filter_upwards [hfar R, hfar m] with k hk hkm hthrough hmem
      apply hbadp
      exact Barrier.mem_prefixBadEvent_of_stem hω hKp hGp hE (Or.inr hr) hm hstem
        (fun h => hsepp (fun i hi => (h i hi).trans (hstem i hi))) hstem
        hk.1 hk.2 hkm.2 hthrough hmem
    · have hext : EndsCCW (Gp ω 0) E (Fp ω 0) := by simpa only [heq] using hr
      obtain ⟨K, hK⟩ := Barrier.exists_prefixBadEvent_of_empty (Gm := Fp) (Gp := Gp)
        hω hFp hGp hE hext hempty hm R
      filter_upwards [hfar R, hfar K] with k hk hkK hthrough hmem
      have hmem' : v k ∈ wedge (Fp ω 0) (Gp ω 0) E hω hFp hGp hE (Or.inr hext) := by
        rw [← wedge_eq_of_boundary_eq hω hKp hFp hGp hGp hE heq rfl hr hext]
        exact hmem
      rcases hK (u k) (v k) hk.1 hk.2 hkK.2 hthrough hmem' with h | h
      · exact hbadFp h
      · exact hbadp h
  refine ⟨hmid, ?_⟩
  filter_upwards [hleftAvoid, hrightAvoid] with k hleft hright hthrough hmem
  have hcover := wedge_eq_union hω hGm hKm hGp hE (Or.inr hl)
    (Or.inr (Barrier.endsCCW_exterior_of_between hω hGm hKm hGp hE hGmKmGp hcorner).1)
    (Or.inr hcorner)
  rw [hcover] at hmem
  rcases hmem with hmem | hmem
  · exact False.elim (hleft hthrough hmem)
  · have hcover' := wedge_eq_union hω hKm hKp hGp hE (Or.inr hmid) (Or.inr hr)
      (Or.inr (Barrier.endsCCW_exterior_of_between hω hGm hKm hGp hE hGmKmGp hcorner).1)
    rw [hcover'] at hmem
    exact hmem.resolve_right (hright hthrough)

end AhlbergHoffman.A2.PartC
