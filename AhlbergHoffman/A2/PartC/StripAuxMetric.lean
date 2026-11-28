/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# Finite geodesic intersections for the strip lemma

All statements in this file are pathwise on the metric event.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

open SimpleGraph

theorem strip_walkCost_reverse (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.reverse = walkCost ω p := by
  simp only [walkCost, Walk.darts_reverse, List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  simp only [Function.comp_apply]
  congr 1
  exact Subtype.ext (Dart.edge_symm d)

theorem strip_isGeodesic_reverse {ω : Config} {u v : ℤ × ℤ} {p : grid.Walk u v}
    (hp : IsGeodesic ω p) : IsGeodesic ω p.reverse := by
  rw [IsGeodesic, strip_walkCost_reverse, hp, Shape.passageTime_symm]

theorem strip_isGeodesic_subwalk {ω : Config} (hω : IsMetricConfig ω)
    {a b u v : ℤ × ℤ} {p : grid.Walk u v} {q : grid.Walk a b}
    (hp : IsGeodesic ω p) (hq : q.IsSubwalk p) : IsGeodesic ω q := by
  obtain ⟨r, s, rfl⟩ := hq
  obtain ⟨q', hq', _⟩ := hω.2.2 a b
  have hle := Glue.passageTime_le ω ((r.append q').append s)
  rw [← hp, Glue.walkCost_append, Glue.walkCost_append, Glue.walkCost_append,
    Glue.walkCost_append, hq'] at hle
  exact le_antisymm (by simpa only [add_le_add_iff_right, add_le_add_iff_left] using hle)
    (Glue.passageTime_le ω q)

/-- The geodesic between two vertices of a geodesic is contained in it, including its edges.
The two vertices may occur in either order. -/
theorem strip_geodesic_between {ω : Config} (hω : IsMetricConfig ω)
    {u v a b : ℤ × ℤ} {p : grid.Walk u v} (hp : IsGeodesic ω p)
    (ha : a ∈ p.support) (hb : b ∈ p.support) :
    ∃ q : grid.Walk a b, IsGeodesic ω q ∧ q.support ⊆ p.support ∧ q.edges ⊆ p.edges := by
  classical
  by_cases hbd : b ∈ (p.dropUntil a ha).support
  · let q := (p.dropUntil a ha).takeUntil b hbd
    have hsub : q.IsSubwalk p :=
      (Walk.isSubwalk_takeUntil _ hbd).trans (Walk.isSubwalk_dropUntil _ ha)
    exact ⟨q, strip_isGeodesic_subwalk hω hp hsub, hsub.support_subset, hsub.edges_subset⟩
  · have hbt : b ∈ (p.takeUntil a ha).support := by
      have h := hb
      rw [← p.take_spec ha, Walk.mem_support_append_iff] at h
      exact h.resolve_right hbd
    have hbr : b ∈ (p.takeUntil a ha).reverse.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hbt
    let q := (p.takeUntil a ha).reverse.takeUntil b hbr
    have hr := strip_isGeodesic_reverse
      (strip_isGeodesic_subwalk hω hp (Walk.isSubwalk_takeUntil _ ha))
    refine ⟨q, strip_isGeodesic_subwalk hω hr (Walk.isSubwalk_takeUntil _ hbr), ?_, ?_⟩
    · intro z hz
      have hz' := Walk.support_takeUntil_subset_support _ hbr hz
      rw [Walk.support_reverse, List.mem_reverse] at hz'
      exact p.support_takeUntil_subset_support ha hz'
    · intro e he
      have he' := Walk.edges_takeUntil_subset_edges _ hbr he
      rw [Walk.edges_reverse, List.mem_reverse] at he'
      exact p.edges_takeUntil_subset_edges ha he'

/-- Uniqueness gives containment of every geodesic with both endpoints on another geodesic. -/
theorem strip_geodesic_subset {ω : Config} (hω : IsMetricConfig ω)
    {u v a b : ℤ × ℤ} {p : grid.Walk u v} {q : grid.Walk a b}
    (hp : IsGeodesic ω p) (hq : IsGeodesic ω q)
    (ha : a ∈ p.support) (hb : b ∈ p.support) :
    q.support ⊆ p.support ∧ q.edges ⊆ p.edges := by
  obtain ⟨r, hr, hrs, hre⟩ := strip_geodesic_between hω hp ha hb
  have heq : q = r := (hω.2.2 a b).unique hq hr
  exact heq ▸ ⟨hrs, hre⟩

/-- A point off a second geodesic can reach at least one endpoint of its own geodesic
without meeting the second one. -/
theorem strip_exists_endpoint_walk {ω : Config} (hω : IsMetricConfig ω)
    {u v a b z : ℤ × ℤ} {p : grid.Walk u v} {q : grid.Walk a b}
    (hp : IsGeodesic ω p) (hq : IsGeodesic ω q)
    (hz : z ∈ p.support) (hzq : z ∉ q.support) :
    (∃ r : grid.Walk z u, (∀ x ∈ r.support, x ∈ p.support) ∧
      ∀ x ∈ r.support, x ∉ q.support) ∨
    (∃ r : grid.Walk z v, (∀ x ∈ r.support, x ∈ p.support) ∧
      ∀ x ∈ r.support, x ∉ q.support) := by
  classical
  let s := p.takeUntil z hz
  let t := p.dropUntil z hz
  by_cases hs : ∀ x ∈ s.support, x ∉ q.support
  · left
    refine ⟨s.reverse, ?_, ?_⟩
    · intro x hx
      exact p.support_takeUntil_subset_support hz
        (by simpa only [Walk.support_reverse, List.mem_reverse] using hx)
    · intro x hx
      exact hs x (by simpa only [Walk.support_reverse, List.mem_reverse] using hx)
  · right
    refine ⟨t, fun x hx => p.support_dropUntil_subset_support hz hx, ?_⟩
    push Not at hs
    obtain ⟨x, hxs, hxq⟩ := hs
    intro y hyt hyq
    let r := (s.dropUntil x hxs).append (t.takeUntil y hyt)
    have hsub : r.IsSubwalk p := by
      refine ⟨s.takeUntil x hxs, t.dropUntil y hyt, ?_⟩
      dsimp [r]
      rw [Walk.append_assoc, Walk.take_spec, ← Walk.append_assoc, Walk.take_spec]
      exact (p.take_spec hz).symm
    have hseg := strip_isGeodesic_subwalk hω hp hsub
    have hzseg : z ∈ r.support :=
      (Walk.mem_support_append_iff _ _).2 (Or.inr (Walk.start_mem_support _))
    exact hzq ((strip_geodesic_subset hω hq hseg hxq hyq).1 hzseg)

end AhlbergHoffman.A2.PartC
