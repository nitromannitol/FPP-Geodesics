/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.StripAuxMetric
public import AhlbergHoffman.A2.Core

/-! # Extremal vertices of a finite geodesic -/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman.A2

theorem mem_takeUntil_of_idxOf_le {u v x y : ℤ × ℤ} (p : grid.Walk u v)
    (hx : x ∈ p.support) (hy : y ∈ p.support)
    (hxy : p.support.idxOf x ≤ p.support.idxOf y) :
    x ∈ (p.takeUntil y hy).support := by
  have hlen : p.support.idxOf x ≤ (p.takeUntil y hy).length := by
    rw [SimpleGraph.Walk.length_takeUntil]
    exact hxy
  have hget := p.getVert_takeUntil hy hlen
  have hmem := SimpleGraph.Walk.getVert_mem_support (p.takeUntil y hy) (p.support.idxOf x)
  rw [hget, p.getVert_support_idxOf hx] at hmem
  exact hmem

theorem mem_dropUntil_of_idxOf_le {u v x y : ℤ × ℤ} (p : grid.Walk u v)
    (hx : x ∈ p.support) (hy : y ∈ p.support)
    (hxy : p.support.idxOf y ≤ p.support.idxOf x) :
    x ∈ (p.dropUntil y hy).support := by
  let j := p.support.idxOf x - p.support.idxOf y
  have hget : (p.dropUntil y hy).getVert j = p.getVert (p.support.idxOf x) := by
    dsimp [j]
    rw [SimpleGraph.Walk.dropUntil_eq_drop, SimpleGraph.Walk.getVert_copy,
      SimpleGraph.Walk.drop_getVert]
    congr 1
    omega
  have hmem := SimpleGraph.Walk.getVert_mem_support (p.dropUntil y hy) j
  rw [hget, p.getVert_support_idxOf hx] at hmem
  exact hmem

/-- The global projection extrema of a finite geodesic either bracket its marked vertex or one
of the two endpoint subgeodesics contains that vertex. -/
theorem exists_bracket_extrema {ω : Config} {u v : ℤ × ℤ} {p : grid.Walk u v}
    (hω : IsMetricConfig ω) (hp : IsGeodesic ω p) (hzero : (0 : ℤ × ℤ) ∈ p.support)
    (ξ : ℤ × ℤ) :
    ∃ s t : ℤ × ℤ, s ∈ p.support ∧ t ∈ p.support ∧
      (∀ x ∈ p.support, dotZ ξ s ≤ dotZ ξ x ∧ dotZ ξ x ≤ dotZ ξ t) ∧
      ((∃ q : grid.Walk s t, IsGeodesic ω q ∧ (0 : ℤ × ℤ) ∈ q.support ∧
          q.support ⊆ p.support) ∨
        (0 : ℤ × ℤ) ∈ geoSet ω u s ∨ (0 : ℤ × ℤ) ∈ geoSet ω t v) := by
  classical
  have hSf : {x | x ∈ p.support}.Finite := List.finite_toSet p.support
  have hSne : {x | x ∈ p.support}.Nonempty := ⟨u, p.start_mem_support⟩
  obtain ⟨s, hs, hsmin⟩ := Set.exists_min_image _ (dotZ ξ) hSf hSne
  obtain ⟨t, ht, htmax⟩ := Set.exists_max_image _ (dotZ ξ) hSf hSne
  have hext : ∀ x ∈ p.support, dotZ ξ s ≤ dotZ ξ x ∧ dotZ ξ x ≤ dotZ ξ t := by
    intro x hx
    exact ⟨hsmin x hx, htmax x hx⟩
  let is := p.support.idxOf s
  let it := p.support.idxOf t
  let iz := p.support.idxOf 0
  by_cases hleft : iz < is
  · have hzS : (0 : ℤ × ℤ) ∈ (p.takeUntil s hs).support :=
      mem_takeUntil_of_idxOf_le p hzero hs (by simpa [iz, is] using Nat.le_of_lt hleft)
    have hsub := SimpleGraph.Walk.isSubwalk_takeUntil p hs
    have hq : IsGeodesic ω (p.takeUntil s hs) := strip_isGeodesic_subwalk hω hp hsub
    exact ⟨s, t, hs, ht, hext, Or.inr (Or.inl ⟨p.takeUntil s hs, hq, hzS⟩)⟩
  · by_cases hright : it < iz
    · have hzT : (0 : ℤ × ℤ) ∈ (p.dropUntil t ht).support :=
        mem_dropUntil_of_idxOf_le p hzero ht (by simpa [iz, it] using Nat.le_of_lt hright)
      have hsub := SimpleGraph.Walk.isSubwalk_dropUntil p ht
      have hq : IsGeodesic ω (p.dropUntil t ht) := strip_isGeodesic_subwalk hω hp hsub
      exact ⟨s, t, hs, ht, hext, Or.inr (Or.inr ⟨p.dropUntil t ht, hq, hzT⟩)⟩
    · have hisz : is ≤ iz := Nat.le_of_not_gt hleft
      have hizt : iz ≤ it := Nat.le_of_not_gt hright
      let pref := p.takeUntil 0 hzero
      let suff := p.dropUntil 0 hzero
      have hsPref : s ∈ pref.support :=
        mem_takeUntil_of_idxOf_le p hs hzero (by simpa [is, iz] using hisz)
      have htSuff : t ∈ suff.support :=
        mem_dropUntil_of_idxOf_le p ht hzero (by simpa [it, iz] using hizt)
      let q := (pref.dropUntil s hsPref).append (suff.takeUntil t htSuff)
      have hsub : q.IsSubwalk p := by
        refine ⟨pref.takeUntil s hsPref, suff.dropUntil t htSuff, ?_⟩
        dsimp [q]
        rw [SimpleGraph.Walk.append_assoc, SimpleGraph.Walk.take_spec,
          ← SimpleGraph.Walk.append_assoc, SimpleGraph.Walk.take_spec]
        exact (p.take_spec hzero).symm
      have hq : IsGeodesic ω q := strip_isGeodesic_subwalk hω hp hsub
      have hzq : (0 : ℤ × ℤ) ∈ q.support := by
        apply (SimpleGraph.Walk.mem_support_append_iff _ _).2
        right
        exact SimpleGraph.Walk.start_mem_support _
      exact ⟨s, t, hs, ht, hext,
        Or.inl ⟨q, hq, hzq, hsub.support_subset⟩⟩

end AhlbergHoffman.A2.PartC
