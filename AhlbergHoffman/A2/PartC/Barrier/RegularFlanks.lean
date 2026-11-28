/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.RegularPartition
public import AhlbergHoffman.A2.PartC.Barrier.InnerArcs
public import AhlbergHoffman.A2.PartC.Barrier.RegularDirections

/-! # Exclusion from flanks and regular-endpoint sectors -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

theorem regular_eventually_exclude_left_flank {ω : Config} (hω : IsMetricConfig ω)
    {G F : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {N L : ℕ → ℤ × ℤ}
    (hG : G ω 0 ∈ rays ω 0) (hF : F ω 0 ∈ rays ω 0)
    (hN : N ∈ rays ω 0) (hL : L ∈ rays ω 0)
    (houter : EndsCCW (G ω 0) N L)
    {m R : ℕ} (hm : 1 ≤ m)
    (hbadG : ω ∉ canonicalPrefixBadEvent G m R)
    (hbadF : ω ∉ canonicalPrefixBadEvent F m R)
    (hsep : ¬ AgreeUpTo N (G ω 0) m)
    (hcase : AgreeUpTo L (G ω 0) m ∨
      (L = F ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (F ω 0) g (G ω 0)))
    {u v : ℕ → ℤ × ℤ}
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop) :
    ∀ᶠ k in atTop, 0 ∈ geoSet ω (u k) (v k) →
      v k ∉ wedge L (G ω 0) N hω hL hG hN (Or.inr houter) := by
  have hfar (K : ℕ) : ∀ᶠ k in atTop,
      (K : ℤ) ≤ max |(u k).1| |(u k).2| ∧ (K : ℤ) ≤ max |(v k).1| |(v k).2| := by
    filter_upwards [huv.eventually_ge_atTop (K : ℤ)] with k hk
    exact le_min_iff.mp hk
  rcases hcase with hstem | ⟨heq, hempty⟩
  · filter_upwards [hfar R, hfar m] with k hk hkm hthrough hmem
    apply hbadG
    exact mem_prefixBadEvent_of_stem hω hL hG hN (Or.inr houter) hm hstem
      (fun h => hsep (fun i hi => (h i hi).trans (hstem i hi))) hstem
      hk.1 hk.2 hkm.2 hthrough hmem
  · have hext : EndsCCW (G ω 0) N (F ω 0) := by simpa only [heq] using houter
    obtain ⟨K, hK⟩ := exists_prefixBadEvent_of_empty (Gm := F) (Gp := G)
      hω hF hG hN hext hempty hm R
    filter_upwards [hfar R, hfar K] with k hk hkK hthrough hmem
    have hmem' : v k ∈ wedge (F ω 0) (G ω 0) N hω hF hG hN (Or.inr hext) := by
      rw [← wedge_eq_of_boundary_eq hω hL hF hG hG hN heq rfl houter hext]
      exact hmem
    rcases hK (u k) (v k) hk.1 hk.2 hkK.2 hthrough hmem' with h | h
    · exact hbadF h
    · exact hbadG h

theorem regular_eventually_exclude_right_flank {ω : Config} (hω : IsMetricConfig ω)
    {G F : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {N L : ℕ → ℤ × ℤ}
    (hG : G ω 0 ∈ rays ω 0) (hF : F ω 0 ∈ rays ω 0)
    (hN : N ∈ rays ω 0) (hL : L ∈ rays ω 0)
    (houter : EndsCCW L N (G ω 0))
    {m R : ℕ} (hm : 1 ≤ m)
    (hbadG : ω ∉ canonicalPrefixBadEvent G m R)
    (hbadF : ω ∉ canonicalPrefixBadEvent F m R)
    (hsep : ¬ AgreeUpTo N (G ω 0) m)
    (hcase : AgreeUpTo L (G ω 0) m ∨
      (L = F ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (G ω 0) g (F ω 0)))
    {u v : ℕ → ℤ × ℤ}
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop) :
    ∀ᶠ k in atTop, 0 ∈ geoSet ω (u k) (v k) →
      v k ∉ wedge (G ω 0) L N hω hG hL hN (Or.inr houter) := by
  have hfar (K : ℕ) : ∀ᶠ k in atTop,
      (K : ℤ) ≤ max |(u k).1| |(u k).2| ∧ (K : ℤ) ≤ max |(v k).1| |(v k).2| := by
    filter_upwards [huv.eventually_ge_atTop (K : ℤ)] with k hk
    exact le_min_iff.mp hk
  rcases hcase with hstem | ⟨heq, hempty⟩
  · filter_upwards [hfar R, hfar m] with k hk hkm hthrough hmem
    apply hbadG
    exact mem_prefixBadEvent_of_stem hω hG hL hN (Or.inr houter) hm
      (fun i hi => (hstem i hi).symm) hsep (fun _ _ => rfl)
      hk.1 hk.2 hkm.2 hthrough hmem
  · have hext : EndsCCW (F ω 0) N (G ω 0) := by simpa only [heq] using houter
    obtain ⟨K, hK⟩ := exists_prefixBadEvent_of_empty (Gm := G) (Gp := F)
      hω hG hF hN hext hempty hm R
    filter_upwards [hfar R, hfar K] with k hk hkK hthrough hmem
    have hmem' : v k ∈ wedge (G ω 0) (F ω 0) N hω hG hF hN (Or.inr hext) := by
      rw [← wedge_eq_of_boundary_eq hω hG hG hL hF hN rfl heq houter hext]
      exact hmem
    rcases hK (u k) (v k) hk.1 hk.2 hkK.2 hthrough hmem' with h | h
    · exact hbadG h
    · exact hbadF h

end AhlbergHoffman.A2.PartC.Barrier
