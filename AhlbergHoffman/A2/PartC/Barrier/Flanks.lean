/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.CanonicalPrefixAux
public import AhlbergHoffman.A2.PartC.Obligations.Wedge

/-! # Flank wedges and the measurable prefix-exclusion events

These deterministic implications use the stem lemma and the squeezing lemma for empty intervals.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartC.Barrier

/-- A midpoint in a flank whose boundary rays have a common prefix lies in the corresponding
bad-prefix event. The reference ray must have left that prefix. -/
theorem mem_prefixBadEvent_of_stem {ω : Config} (hω : IsMetricConfig ω)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {Rm Rp E : ℕ → ℤ × ℤ}
    (hRm : Rm ∈ rays ω 0) (hRp : Rp ∈ rays ω 0) (hE : E ∈ rays ω 0)
    (hext : Rm = Rp ∨ EndsCCW Rp E Rm) {m R : ℕ} (hm : 1 ≤ m)
    (hstem : AgreeUpTo Rm Rp m) (hEm : ¬ AgreeUpTo E Rm m)
    (hG : AgreeUpTo Rm (G ω 0) m) {u v : ℤ × ℤ}
    (hu : (R : ℤ) ≤ max |u.1| |u.2|) (hv : (R : ℤ) ≤ max |v.1| |v.2|)
    (hvm : (m : ℤ) ≤ max |v.1| |v.2|) (hthrough : 0 ∈ geoSet ω u v)
    (hmem : v ∈ wedge Rm Rp E hω hRm hRp hE hext) :
    ω ∈ canonicalPrefixBadEvent G m R := by
  obtain ⟨q, hq, -⟩ := hω.2.2 0 v
  have hvm' : (m : ℤ) ≤ max |(v - 0).1| |(v - 0).2| := by
    simpa only [sub_zero] using hvm
  obtain ⟨hlen, hprefix⟩ := geodesic_prefix_of_mem_wedge hω hRm hRp hE hext
    hm hstem hEm hmem hvm' q hq
  exact ⟨u, v, hu, hv, hthrough, q, hq, hlen,
    fun i hi => (hprefix i hi).trans (hG i hi)⟩

/-- In an empty flank, a sufficiently distant midpoint lies in the bad-prefix event of one
of its two boundary families. The radius depends on the fixed configuration and depth. -/
theorem exists_prefixBadEvent_of_empty {ω : Config} (hω : IsMetricConfig ω)
    {Gm Gp : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {E : ℕ → ℤ × ℤ}
    (hGm : Gm ω 0 ∈ rays ω 0) (hGp : Gp ω 0 ∈ rays ω 0) (hE : E ∈ rays ω 0)
    (hext : EndsCCW (Gp ω 0) E (Gm ω 0))
    (hempty : ∀ g ∈ rays ω 0, ¬ EndsCCW (Gm ω 0) g (Gp ω 0))
    {m : ℕ} (hm : 1 ≤ m) (R : ℕ) :
    ∃ K : ℕ, ∀ u v : ℤ × ℤ,
      (R : ℤ) ≤ max |u.1| |u.2| → (R : ℤ) ≤ max |v.1| |v.2| →
      (K : ℤ) ≤ max |v.1| |v.2| → 0 ∈ geoSet ω u v →
      v ∈ wedge (Gm ω 0) (Gp ω 0) E hω hGm hGp hE (Or.inr hext) →
        ω ∈ canonicalPrefixBadEvent Gm m R ∨ ω ∈ canonicalPrefixBadEvent Gp m R := by
  obtain ⟨K, hK⟩ := exists_geodesic_prefix_of_empty hω hGm hGp hE hext hempty hm
  refine ⟨K, fun u v hu hv hKv hthrough hmem => ?_⟩
  obtain ⟨q, hq, -⟩ := hω.2.2 0 v
  have hKv' : (K : ℤ) ≤ max |(v - 0).1| |(v - 0).2| := by
    simpa only [sub_zero] using hKv
  obtain ⟨hlen, hprefix | hprefix⟩ := hK v hmem hKv' q hq
  · exact Or.inl ⟨u, v, hu, hv, hthrough, q, hq, hlen, hprefix⟩
  · exact Or.inr ⟨u, v, hu, hv, hthrough, q, hq, hlen, hprefix⟩

end AhlbergHoffman.A2.PartC.Barrier
