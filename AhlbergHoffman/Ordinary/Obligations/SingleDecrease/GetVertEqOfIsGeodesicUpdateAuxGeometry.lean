/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Stability.Raise
public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.R413.Chunk.Path

/-!
# Helpers for position preservation after lowering one ray edge

Source: Part I, Section 9.

Pathwise facts about one lowered configuration `ω' = update ω e s` with `s ≤ ω e`:

* `isGeodesic_update_of_mem_edges`: a simple `ω`-geodesic through `e` is still a geodesic of `ω'`
  (any simple competitor uses `e` at most once, so it saves at most `ω e - s`);
* `exists_getVert_of_mem_edges`: an edge of a walk is traversed at some index `m`;
* `passageTime_getVert_succ`: along a geodesic the passage time grows by the weight of the step;
* `walk_getVert_eq_of_isGeodesic_rayPrefix`: with unique geodesics, a geodesic walk from the root of
  a ray that passes through `g n` at index `j` follows the ray up to `j`, if the ray's prefix of
  length `n` is a geodesic.
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.Ordinary.GetVertEqOfIsGeodesicUpdateAux

open AhlbergHoffman.R418.Exist (wt)

/-! ### A geodesic through the lowered edge stays a geodesic -/

theorem walkCost_bypass_le (ω : Config) {u z : ℤ × ℤ} (p : grid.Walk u z) :
    walkCost ω p.bypass ≤ walkCost ω p := by
  unfold walkCost
  exact (p.darts_bypass_sublist_darts.map
    (fun d => ω ⟨d.edge, d.edge_mem⟩)).sum_le_sum (fun _ _ => zero_le)

theorem walkCost_update_eq_of_mem_edges {ω : Config} {e : Edge} {s : NNReal}
    {u z : ℤ × ℤ} {p : grid.Walk u z} (hp : p.IsPath)
    (he : (e : Sym2 (ℤ × ℤ)) ∈ p.edges) :
    (walkCost (Function.update ω e s) p : ℝ) = walkCost ω p - ((ω e : ℝ) - s) := by
  have h := R418.Trap.walkCost_raise (ω := ω) (ω' := Function.update ω e s)
    (e := e) (fun f hf => Function.update_of_ne hf s ω) p
  rw [Function.update_self, List.count_eq_one_of_mem hp.edges_nodup he] at h
  push_cast at h
  linarith only [h]

theorem walkCost_le_update_add {ω : Config} {e : Edge} {s : NNReal}
    (hs : s ≤ ω e) {u z : ℤ × ℤ} {p : grid.Walk u z} (hp : p.IsPath) :
    (walkCost ω p : ℝ) ≤ walkCost (Function.update ω e s) p + ((ω e : ℝ) - s) := by
  have h := R418.Trap.walkCost_raise_le (ω := Function.update ω e s) (ω' := ω)
    (e := e) (fun f hf => (Function.update_of_ne hf s ω).symm)
    (by simpa only [Function.update_self] using hs) p hp
  simpa only [Function.update_self] using h

/-- Lowering an edge on a simple minimizing path keeps the path minimizing. -/
theorem isGeodesic_update_of_mem_edges {ω : Config} {e : Edge} {s : NNReal}
    (hs : s ≤ ω e) {u z : ℤ × ℤ} {p : grid.Walk u z}
    (hp : p.IsPath) (hg : IsGeodesic ω p)
    (he : (e : Sym2 (ℤ × ℤ)) ∈ p.edges) :
    IsGeodesic (Function.update ω e s) p := by
  have hn : Nonempty (grid.Walk u z) := ⟨p⟩
  change walkCost (Function.update ω e s) p = _
  refine le_antisymm (le_ciInf fun q => ?_) (Glue.passageTime_le _ p)
  have hq := walkCost_le_update_add (e := e) hs q.bypass_isPath
  have hold : (walkCost ω p : ℝ) ≤ walkCost ω q.bypass := by
    rw [hg]
    exact_mod_cast Glue.passageTime_le ω q.bypass
  have hcost := walkCost_update_eq_of_mem_edges (ω := ω) (s := s) hp he
  have hnew : (walkCost (Function.update ω e s) p : ℝ) ≤
      walkCost (Function.update ω e s) q.bypass := by
    linarith only [hcost, hold, hq]
  exact (NNReal.coe_le_coe.mp hnew).trans (walkCost_bypass_le _ q)

/-! ### Walk bookkeeping -/

/-- An edge of a walk is traversed at some index. -/
theorem exists_getVert_of_mem_edges {u z : ℤ × ℤ} (p : grid.Walk u z) {e : Sym2 (ℤ × ℤ)}
    (he : e ∈ p.edges) : ∃ m < p.length, s(p.getVert m, p.getVert (m + 1)) = e := by
  rw [SimpleGraph.Walk.edges, List.mem_map] at he
  obtain ⟨d, hd, rfl⟩ := he
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hd
  refine ⟨m, by simpa using hm, ?_⟩
  rw [SimpleGraph.Walk.darts_getElem_eq_getVert]
  rfl

/-- A step of a walk is an edge of the walk. -/
theorem mem_edges_getVert {u z : ℤ × ℤ} (p : grid.Walk u z) {m : ℕ} (hm : m < p.length) :
    s(p.getVert m, p.getVert (m + 1)) ∈ p.edges := by
  have hid : m < p.darts.length := by rwa [SimpleGraph.Walk.length_darts]
  rw [SimpleGraph.Walk.edges, List.mem_map]
  refine ⟨p.darts[m], List.getElem_mem hid, ?_⟩
  rw [SimpleGraph.Walk.darts_getElem_eq_getVert]
  rfl

/-- The step of a geodesic from index `m` to `m + 1` adds its weight to the passage time. -/
theorem passageTime_getVert_succ {ω : Config} {u v : ℤ × ℤ} {p : grid.Walk u v}
    (hp : IsGeodesic ω p) {m : ℕ} (hm : m < p.length) :
    (passageTime ω u (p.getVert (m + 1)) : ℝ) =
      passageTime ω u (p.getVert m) + wt ω (p.getVert m) (p.getVert (m + 1)) := by
  have h1 := R418.Trap.passageTime_getVert hp (j := m + 1) hm
  have h2 := R418.Trap.passageTime_getVert hp (j := m) hm.le
  rw [h1, h2, Finset.sum_range_succ]

/-- The weight of a step along the edge `{a, b}` of the grid is the weight of that edge. -/
theorem wt_eq_of_coe_eq {ω : Config} {e : Edge} {a b : ℤ × ℤ} (hab : grid.Adj a b)
    (h : (e : Sym2 (ℤ × ℤ)) = s(a, b)) : wt ω a b = ω e := by
  have : (⟨s(a, b), hab⟩ : Edge) = e := Subtype.ext h.symm
  simp [wt, hab, this]

/-- With unique finite geodesics, a geodesic walk from the root of a path whose prefix to `g n` is
a geodesic, and which passes through `g n` at index `j`, has followed the path from the root. -/
theorem walk_getVert_eq_of_isGeodesic_rayPrefix {ω : Config}
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {g : ℕ → ℤ × ℤ}
    (hadj : ∀ k, grid.Adj (g k) (g (k + 1))) {n : ℕ} (hn : IsGeodesic ω (Glue.rayPrefix g hadj n))
    {z : ℤ × ℤ} {p : grid.Walk (g 0) z} (hp : IsGeodesic ω p) {j : ℕ} (hj : j ≤ p.length)
    (h : p.getVert j = g n) : j = n ∧ ∀ i ≤ j, p.getVert i = g i := by
  set q := (p.take j).copy rfl h
  have hq : IsGeodesic ω q := by
    have := R418.Trap.isGeodesic_take hp j
    unfold IsGeodesic at this ⊢
    rw [Glue.walkCost_copy, this]
    simp only [h]
  have heq : q = Glue.rayPrefix g hadj n := (hu _ _).unique hq hn
  have hl := congrArg SimpleGraph.Walk.length heq
  simp only [q, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length, Glue.length_rayPrefix,
    min_eq_left hj] at hl
  refine ⟨hl, fun i hi => ?_⟩
  have hv := congrArg (fun r => SimpleGraph.Walk.getVert r i) heq
  simp only [q, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert, min_eq_right hi] at hv
  rw [hv, R418.Trap.getVert_rayPrefix g hadj (hl ▸ hi)]

end AhlbergHoffman.Ordinary.GetVertEqOfIsGeodesicUpdateAux
