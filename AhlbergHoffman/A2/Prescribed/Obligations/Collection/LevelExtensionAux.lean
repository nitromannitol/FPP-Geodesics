/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.R418.Trap.Walk

/-!
# Helpers for the level extension

Deterministic facts on a configuration with unique finite geodesics, used for the level counting and the
joint feasibility of the further site (Part III, Section 2):

* `levelExt_suffix_eq`: two geodesics to the same terminal that meet at a vertex have the same suffix;
* `levelExt_prefix_eq`: a geodesic through `a'` begins with the unique geodesic to `a'`;
* `levelExt_geodesic_meets_edges`: a geodesic from `v` cannot avoid the deleted edges when the deleted
  distance exceeds the passage time through `a`;
* `levelExt_through_endpoint`: a geodesic from `v` that uses an edge of a prefix `W` of a geodesic from
  `a` to the same terminal passes through the last vertex of `W`;
* `levelExt_nil_level`: the empty path witnesses every level below `-T(a, v)`;
* `levelExt_drop_geodesic`: the suffix of a geodesic at a proper vertex is a geodesic of positive length.
-/

public section

open Filter Set

namespace AhlbergHoffman.A2.Prescribed

/-- Two geodesics to the same terminal that meet at a vertex have the same suffix from it. -/
theorem levelExt_suffix_eq {ω : Config} (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {v a z : ℤ × ℤ} {γ : grid.Walk v z} (hγ : IsGeodesic ω γ) {p : grid.Walk a z}
    (hp : IsGeodesic ω p) {i l : ℕ} (hv : γ.getVert i = p.getVert l) :
    γ.length - i = p.length - l ∧ ∀ k : ℕ, γ.getVert (i + k) = p.getVert (l + k) := by
  have hA : IsGeodesic ω (γ.drop i) := R418.Trap.isGeodesic_drop hγ i
  have hB : IsGeodesic ω ((p.drop l).copy hv.symm rfl) := by
    change walkCost ω ((p.drop l).copy hv.symm rfl) = _
    rw [Glue.walkCost_copy, R418.Trap.isGeodesic_drop hp l, hv]
  have heq : γ.drop i = (p.drop l).copy hv.symm rfl := (hu _ _).unique hA hB
  refine ⟨?_, fun k => ?_⟩
  · have h := congrArg SimpleGraph.Walk.length heq
    simpa [SimpleGraph.Walk.drop_length] using h
  · have h := congrArg (fun r : grid.Walk (γ.getVert i) z => r.getVert k) heq
    simpa [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert] using h

/-- A geodesic from `v` through `a'` begins with the unique geodesic `ρ` from `v` to `a'`. -/
theorem levelExt_prefix_eq {ω : Config} (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {v a' z : ℤ × ℤ} {ρ : grid.Walk v a'} (hρ : IsGeodesic ω ρ) {γ : grid.Walk v z}
    (hγ : IsGeodesic ω γ) {i : ℕ} (hi : i ≤ γ.length) (hv : γ.getVert i = a') :
    i = ρ.length ∧ ∀ l ≤ ρ.length, γ.getVert l = ρ.getVert l := by
  have hA : IsGeodesic ω ((γ.take i).copy rfl hv) := by
    change walkCost ω ((γ.take i).copy rfl hv) = _
    rw [Glue.walkCost_copy, R418.Trap.isGeodesic_take hγ i, hv]
  have heq : (γ.take i).copy rfl hv = ρ := (hu _ _).unique hA hρ
  have hl := congrArg SimpleGraph.Walk.length heq
  simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length, min_eq_left hi] at hl
  refine ⟨hl, fun l hlρ => ?_⟩
  have hv' := congrArg (fun r : grid.Walk v a' => r.getVert l) heq
  simp only [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
    min_eq_right (by omega : l ≤ i)] at hv'
  exact hv'

/-- A geodesic from `v` to `z` cannot avoid a set of edges `E` whose deleted distance from `v` to `z` is
at least `T(a, z) + c`, where `c > T(a, v)`. -/
theorem levelExt_geodesic_meets_edges (ω : Config) (E : Set (Sym2 (ℤ × ℤ))) {a v z : ℤ × ℤ} {c : ℝ}
    (hc : (passageTime ω a v : ℝ) < c)
    (hdel : ENNReal.ofReal ((passageTime ω a z : ℝ) + c) ≤ deletedPassageTime ω E v z)
    {γ : grid.Walk v z} (hγ : IsGeodesic ω γ) : ∃ e ∈ γ.edges, e ∈ E := by
  by_contra hno
  have hno' : ∀ e ∈ γ.edges, e ∉ E := fun e he heE => hno ⟨e, he, heE⟩
  have h1 := (hdel.trans (deletedPassageTime_le_walkCost ω E γ hno'))
  rw [show walkCost ω γ = passageTime ω v z from hγ, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top,
    ENNReal.coe_toReal] at h1
  have h2 := R418.passageTime_tri ω v a z
  have h3 := R418.passageTime_comm ω v a
  linarith

/-- The empty path witnesses every level `c ≤ -T(a, v)` for the further site `v`. -/
theorem levelExt_nil_level (ω : Config) (a v z : ℤ × ℤ) {c : ℝ}
    (hc : c ≤ -(passageTime ω a v : ℝ)) :
    ENNReal.ofReal ((passageTime ω a z : ℝ) + c) ≤
      deletedPassageTime ω {f | f ∈ (SimpleGraph.Walk.nil : grid.Walk a a).edges} v z := by
  have hset : {f | f ∈ (SimpleGraph.Walk.nil : grid.Walk a a).edges} = (∅ : Set (Sym2 (ℤ × ℤ))) := by
    ext f
    simp
  rw [hset, deletedPassageTime_empty, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top,
    ENNReal.coe_toReal]
  have h2 := R418.passageTime_tri ω a v z
  linarith

/-- The suffix of a geodesic at a proper vertex is a geodesic of positive length. -/
theorem levelExt_drop_geodesic {ω : Config} {a a' z : ℤ × ℤ} {p : grid.Walk a z}
    (hp : IsGeodesic ω p) {n : ℕ} (hn : n < p.length) (hv : p.getVert n = a') :
    ∃ q : grid.Walk a' z, IsGeodesic ω q ∧ 0 < q.length := by
  refine ⟨(p.drop n).copy hv rfl, ?_, ?_⟩
  · change walkCost ω ((p.drop n).copy hv rfl) = _
    rw [Glue.walkCost_copy, R418.Trap.isGeodesic_drop hp n, hv]
  · rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length]
    omega

/-- Every edge of a walk is the pair of two consecutive vertices. -/
theorem levelExt_exists_getVert_of_mem_edges {u v : ℤ × ℤ} (p : grid.Walk u v) {s : Sym2 (ℤ × ℤ)}
    (hs : s ∈ p.edges) : ∃ t < p.length, s(p.getVert t, p.getVert (t + 1)) = s := by
  rw [SimpleGraph.Walk.edges, List.mem_map] at hs
  obtain ⟨d, hd, rfl⟩ := hs
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hd
  refine ⟨t, by rwa [SimpleGraph.Walk.length_darts] at ht, ?_⟩
  rw [SimpleGraph.Walk.darts_getElem_eq_getVert]
  rfl

/-- A geodesic from `v` to `z` that uses an edge of a prefix `W` of a geodesic from `a` to `z` passes
through the last vertex `a'` of `W` strictly before `z`. -/
theorem levelExt_through_endpoint {ω : Config}
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {a a' v z : ℤ × ℤ}
    (W : grid.Walk a a') {γ : grid.Walk v z} (hγ : IsGeodesic ω γ) {p : grid.Walk a z}
    (hp : IsGeodesic ω p) (hlen : W.length < p.length)
    (hpre : ∀ l ≤ W.length, p.getVert l = W.getVert l) (hedge : ∃ e ∈ γ.edges, e ∈ W.edges) :
    ∃ i, i < γ.length ∧ γ.getVert i = a' := by
  obtain ⟨e, heγ, heW⟩ := hedge
  obtain ⟨t, ht, hte⟩ := levelExt_exists_getVert_of_mem_edges γ heγ
  obtain ⟨m, hm, hme⟩ := levelExt_exists_getVert_of_mem_edges W heW
  rw [← hme, Sym2.eq_iff] at hte
  have hmeet : ∃ l ≤ W.length, γ.getVert t = W.getVert l := by
    rcases hte with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨m, hm.le, h1⟩
    · exact ⟨m + 1, hm, h1⟩
  obtain ⟨l, hl, hmeet⟩ := hmeet
  have hv : γ.getVert t = p.getVert l := by rw [hmeet, hpre l hl]
  obtain ⟨hlength, hverts⟩ := levelExt_suffix_eq hu hγ hp hv
  refine ⟨t + (W.length - l), by omega, ?_⟩
  rw [hverts, Nat.add_sub_of_le hl, hpre _ le_rfl, SimpleGraph.Walk.getVert_length]

end AhlbergHoffman.A2.Prescribed
