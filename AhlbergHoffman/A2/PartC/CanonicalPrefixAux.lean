/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartC.Defs
public import AhlbergHoffman.A2.Shape.Radial

/-!
# Measurability and monotonicity for canonical prefix exclusion

The event that a finite geodesic through the origin has a long endpoint pair and shares a fixed
prefix with a measurable family is a countable union of tests over endpoints and finite walks.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartC

/-- The event that there is a long endpoint pair whose geodesic through the origin has a forward
geodesic sharing the first `m` edges of the ray `G ω 0`. -/
def canonicalPrefixBadEvent (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (m R : ℕ) : Set Config :=
  {ω | ∃ u v : ℤ × ℤ, (R : ℤ) ≤ max |u.1| |u.2| ∧
    (R : ℤ) ≤ max |v.1| |v.2| ∧ 0 ∈ geoSet ω u v ∧
    ∃ q : grid.Walk 0 v, IsGeodesic ω q ∧ m ≤ q.length ∧
      ∀ i ≤ m, q.getVert i = G ω 0 i}

theorem measurableSet_canonicalPrefixBadEvent
    (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (m R : ℕ) (hG : Measurable G) :
    MeasurableSet (canonicalPrefixBadEvent G m R) := by
  classical
  have hG_eval (i : ℕ) : Measurable fun ω : Config => G ω 0 i := by
    exact (measurable_pi_apply i).comp ((measurable_pi_apply (0 : ℤ × ℤ)).comp hG)
  have hprefix (v : ℤ × ℤ) (q : grid.Walk 0 v) :
      MeasurableSet {ω : Config | ∀ i ≤ m, q.getVert i = G ω 0 i} := by
    have heq : {ω : Config | ∀ i ≤ m, q.getVert i = G ω 0 i} =
        ⋂ i ∈ Finset.range (m + 1), {ω : Config | q.getVert i = G ω 0 i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
      constructor
      · intro h i hi
        exact h i (by omega)
      · intro h i hi
        exact h i (by omega)
    rw [heq]
    exact Finset.measurableSet_biInter _ fun i _ =>
      measurableSet_eq_fun measurable_const (hG_eval i)
  have hgeo (u v : ℤ × ℤ) (p : grid.Walk u v) :
      MeasurableSet {ω : Config | IsGeodesic ω p} := by
    change MeasurableSet {ω : Config | walkCost ω p = passageTime ω u v}
    exact measurableSet_eq_fun (Shape.measurable_walkCost p) (Shape.measurable_passageTime u v)
  have hexpand : canonicalPrefixBadEvent G m R =
      ⋃ u : ℤ × ℤ, ⋃ v : ℤ × ℤ, ⋃ p : grid.Walk u v, ⋃ q : grid.Walk 0 v,
        {ω : Config | (R : ℤ) ≤ max |u.1| |u.2| ∧
          (R : ℤ) ≤ max |v.1| |v.2| ∧ 0 ∈ p.support ∧ m ≤ q.length ∧
          (∀ i ≤ m, q.getVert i = G ω 0 i) ∧ IsGeodesic ω p ∧ IsGeodesic ω q} := by
    ext ω
    constructor
    · intro h
      change ∃ u v, (R : ℤ) ≤ max |u.1| |u.2| ∧
        (R : ℤ) ≤ max |v.1| |v.2| ∧ 0 ∈ geoSet ω u v ∧
        ∃ q : grid.Walk 0 v, IsGeodesic ω q ∧ m ≤ q.length ∧
          ∀ i ≤ m, q.getVert i = G ω 0 i at h
      rcases h with ⟨u, v, hRu, hRv, hgeoSet, q, hq, hqlen, hprefix⟩
      rcases (AhlbergHoffman.A2.mem_geoSet).mp hgeoSet with ⟨p, hp, hzero⟩
      refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v,
        Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q, ?_⟩⟩⟩⟩
      exact ⟨hRu, hRv, hzero, hqlen, hprefix, hp, hq⟩
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨u, hu⟩
      rcases Set.mem_iUnion.mp hu with ⟨v, hv⟩
      rcases Set.mem_iUnion.mp hv with ⟨p, hpSet⟩
      rcases Set.mem_iUnion.mp hpSet with ⟨q, hqSet⟩
      change (R : ℤ) ≤ max |u.1| |u.2| ∧ (R : ℤ) ≤ max |v.1| |v.2| ∧
          0 ∈ p.support ∧ m ≤ q.length ∧ (∀ i ≤ m, q.getVert i = G ω 0 i) ∧
          IsGeodesic ω p ∧ IsGeodesic ω q at hqSet
      rcases hqSet with ⟨hRu, hRv, hzero, hqlen, hprefix, hp, hq⟩
      exact ⟨u, v, hRu, hRv,
        AhlbergHoffman.A2.mem_geoSet.mpr ⟨p, hp, hzero⟩, q, hq, hqlen, hprefix⟩
  rw [hexpand]
  apply MeasurableSet.iUnion
  intro u
  apply MeasurableSet.iUnion
  intro v
  apply MeasurableSet.iUnion
  intro p
  apply MeasurableSet.iUnion
  intro q
  by_cases hC : (R : ℤ) ≤ max |u.1| |u.2| ∧ (R : ℤ) ≤ max |v.1| |v.2| ∧
      0 ∈ p.support ∧ m ≤ q.length
  · have heq : {ω : Config | (R : ℤ) ≤ max |u.1| |u.2| ∧
        (R : ℤ) ≤ max |v.1| |v.2| ∧ 0 ∈ p.support ∧ m ≤ q.length ∧
        (∀ i ≤ m, q.getVert i = G ω 0 i) ∧ IsGeodesic ω p ∧ IsGeodesic ω q} =
      {ω : Config | (∀ i ≤ m, q.getVert i = G ω 0 i) ∧ IsGeodesic ω p ∧ IsGeodesic ω q} := by
        ext ω
        simp [hC]
    rw [heq]
    have hEq : {ω : Config | (∀ i ≤ m, q.getVert i = G ω 0 i) ∧ IsGeodesic ω p ∧ IsGeodesic ω q} =
        {ω : Config | ∀ i ≤ m, q.getVert i = G ω 0 i} ∩
          ({ω : Config | IsGeodesic ω p} ∩ {ω : Config | IsGeodesic ω q}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [hEq]
    exact (hprefix v q).inter ((hgeo u v p).inter (hgeo 0 v q))
  · have heq : {ω : Config | (R : ℤ) ≤ max |u.1| |u.2| ∧
        (R : ℤ) ≤ max |v.1| |v.2| ∧ 0 ∈ p.support ∧ m ≤ q.length ∧
        (∀ i ≤ m, q.getVert i = G ω 0 i) ∧ IsGeodesic ω p ∧ IsGeodesic ω q} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hC ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    rw [heq]
    exact MeasurableSet.empty

theorem canonicalPrefixBadEvent_mono (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    {m m' R R' : ℕ} (hm : m ≤ m') (hR : R ≤ R') :
    canonicalPrefixBadEvent G m' R' ⊆ canonicalPrefixBadEvent G m R := by
  have hR' : (R : ℤ) ≤ (R' : ℤ) := by exact_mod_cast hR
  rintro ω ⟨u, v, hu, hv, hthrough, q, hq, hlen, hprefix⟩
  refine ⟨u, v, ?_, ?_, hthrough, q, hq, hm.trans hlen, ?_⟩
  · exact hR'.trans hu
  · exact hR'.trans hv
  · intro i hi
    exact hprefix i (hi.trans hm)

end AhlbergHoffman.A2.PartC
