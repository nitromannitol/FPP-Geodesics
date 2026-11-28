/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.ContactCoreUpper
public import AhlbergHoffman.A2.PartC.StripAuxMetric
public import AhlbergHoffman.R418.Trap.Walk

/-! # Connected intersections of geodesic rays -/

@[expose] public section

open Set SimpleGraph

namespace AhlbergHoffman.A2.PartB.Late

/-- Every intermediate vertex between two meetings with a geodesic ray
belongs to that ray. The roots of the two rays may differ. -/
theorem ray_mem_range_between {ω : Config} (hω : IsMetricConfig ω)
    {g L : ℕ → ℤ × ℤ} {v w : ℤ × ℤ}
    (hg : g ∈ rays ω v) (hL : L ∈ rays ω w)
    {i j n : ℕ} (hi : g i ∈ range L) (hj : g j ∈ range L)
    (hin : i ≤ n) (hnj : n ≤ j) : g n ∈ range L := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  let p := Glue.rayPrefix L hL.2.1 (max a b)
  have hp : IsGeodesic ω p := Glue.isGeodesic_rayPrefix hL.2.1 hL.2.2 _
  have hpa : g i ∈ p.support := by
    rw [← ha, Glue.support_rayPrefix, List.mem_map]
    exact ⟨a, List.mem_range.mpr (by omega), rfl⟩
  have hpb : g j ∈ p.support := by
    rw [← hb, Glue.support_rayPrefix, List.mem_map]
    exact ⟨b, List.mem_range.mpr (by omega), rfl⟩
  let q := raySegment g hg.2.1 i (j - i)
  have hq : IsGeodesic ω q := hg.2.2 i (j - i)
  have hqend : g (i + (j - i)) ∈ p.support := by
    rw [Nat.add_sub_of_le (hin.trans hnj)]
    exact hpb
  have hsub := (PartC.strip_geodesic_subset hω hp hq hpa hqend).1
  have hgn : g n ∈ q.support := by
    rw [Glue.support_raySegment, List.mem_map]
    refine ⟨n - i, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_sub_of_le hin]
  have hnp := hsub hgn
  rw [Glue.support_rayPrefix, List.mem_map] at hnp
  obtain ⟨k, -, hk⟩ := hnp
  exact ⟨k, hk⟩

/-- After a meeting with a boundary, departure from its range prevents
all later meetings, even with vertices earlier than the contact vertex. -/
theorem ray_notMem_range_after_departure {ω : Config} (hω : IsMetricConfig ω)
    {g L : ℕ → ℤ × ℤ} {v w : ℤ × ℤ}
    (hg : g ∈ rays ω v) (hL : L ∈ rays ω w)
    {i j : ℕ} (hi : g i ∈ range L) (hij : i ≤ j) (hj : g j ∉ range L) :
    ∀ k, j ≤ k → g k ∉ range L := by
  intro k hjk hk
  exact hj (ray_mem_range_between hω hg hL hi hk hij hjk)

/-- A ray avoiding a set cannot return across a boundary vertex in that
set. This includes traversal of the boundary in the reverse direction. -/
theorem contact_index_gt_of_avoiding {ω : Config} (hω : IsMetricConfig ω)
    {g L : ℕ → ℤ × ℤ} {v w : ℤ × ℤ}
    (hg : g ∈ rays ω v) (hL : L ∈ rays ω w)
    {S : Set (ℤ × ℤ)} (hgS : Disjoint (range g) S)
    {c a b : ℕ} (hc : L c ∈ S) (hca : c < a)
    (ha : L a ∈ range g) (hb : L b ∈ range g) : c < b := by
  by_contra hcb
  have hm : L c ∈ range g :=
    ray_mem_range_between hω hL hg hb ha (by omega) hca.le
  exact disjoint_left.mp hgS hm hc

/-- From any contact beyond an avoided boundary vertex, choose the last
contact. It remains beyond that vertex, even if the common segment is
traversed backwards. -/
theorem exists_last_contact_beyond_avoided_vertex {ω : Config} (hω : IsMetricConfig ω)
    {g L : ℕ → ℤ × ℤ} {v w : ℤ × ℤ}
    (hg : g ∈ rays ω v) (hL : L ∈ rays ω w) (hnc : ¬ Coalesce g L)
    {S : Set (ℤ × ℤ)} (hgS : Disjoint (range g) S)
    {c a t : ℕ} (hc : L c ∈ S) (hca : c < a) (hta : g t = L a) :
    ∃ i k, c < k ∧ g i = L k ∧ ∀ n, i < n → g n ∉ range L := by
  have hgr := Glue.isRay_planar hω.1 hg.2
  have hfin := PartA.finite_range_inter_of_not_coalesce hω
    (show g ∈ rays ω (g 0) from hg.1.symm ▸ hg)
    (show L ∈ rays ω (L 0) from hL.1.symm ▸ hL) hnc
  have hindices : (g ⁻¹' (range g ∩ range L)).Finite := hfin.preimage hgr.injective.injOn
  obtain ⟨i, hi, hmax⟩ := Set.exists_max_image (g ⁻¹' (range g ∩ range L)) id hindices
    ⟨t, ⟨t, rfl⟩, ⟨a, hta.symm⟩⟩
  obtain ⟨-, k, hk⟩ := hi
  refine ⟨i, k, contact_index_gt_of_avoiding hω hg hL hgS hc hca
    ⟨t, hta⟩ ⟨i, hk.symm⟩, hk.symm, fun n hin hn => ?_⟩
  have hle := hmax n ⟨⟨n, rfl⟩, hn⟩
  exact (not_le_of_gt hin) hle

end AhlbergHoffman.A2.PartB.Late
