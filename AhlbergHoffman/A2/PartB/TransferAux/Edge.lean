/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.R418.Stability.Raise

/-!
# Decreasing the weight of an edge on a geodesic

Pathwise ingredients for the one-sided root transfer. All weights remain
nonnegative; the new weight may be zero. No metric-event assumption is made
on the modified configuration. The results do not use an orientation.
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Transfer

theorem walkCost_bypass_le (ω : Config) {u z : ℤ × ℤ} (p : grid.Walk u z) :
    walkCost ω p.bypass ≤ walkCost ω p := by
  unfold walkCost
  exact (p.darts_bypass_sublist_darts.map
    (fun d => ω ⟨d.edge, d.edge_mem⟩)).sum_le_sum (fun _ _ => zero_le)

theorem walkCost_update_eq_of_not_mem_edges {ω : Config} {e : Edge} {s : NNReal}
    {u z : ℤ × ℤ} (p : grid.Walk u z) (he : (e : Sym2 (ℤ × ℤ)) ∉ p.edges) :
    walkCost (Function.update ω e s) p = walkCost ω p := by
  exact R418.Trap.walkCost_raise_eq (fun f hf => Function.update_of_ne hf s ω) p he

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

/-- Decreasing an edge on a simple minimizing path preserves that path, even
when the modified configuration has zero weights or nonunique geodesics. -/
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

/-- A new minimizing walk avoiding the decreased edge was already minimizing. -/
theorem isGeodesic_of_update_of_not_mem_edges {ω : Config} {e : Edge} {s : NNReal}
    (hs : s ≤ ω e) {u z : ℤ × ℤ} {p : grid.Walk u z}
    (hg : IsGeodesic (Function.update ω e s) p)
    (he : (e : Sym2 (ℤ × ℤ)) ∉ p.edges) : IsGeodesic ω p := by
  have hmono : ∀ f, Function.update ω e s f ≤ ω f := by
    intro f
    by_cases hf : f = e
    · subst f
      simpa only [Function.update_self] using hs
    · rw [Function.update_of_ne hf]
  change walkCost ω p = _
  refine le_antisymm ?_ (Glue.passageTime_le ω p)
  rw [← walkCost_update_eq_of_not_mem_edges (s := s) p he, hg]
  exact R418.Trap.passageTime_mono hmono u z

theorem edge_mem_of_getVert {u z : ℤ × ℤ} (p : grid.Walk u z) {i : ℕ}
    (hi : i < p.length) : s(p.getVert i, p.getVert (i + 1)) ∈ p.edges := by
  have hid : i < p.darts.length := by rwa [SimpleGraph.Walk.length_darts]
  rw [SimpleGraph.Walk.edges, List.mem_map]
  refine ⟨p.darts[i], List.getElem_mem hid, ?_⟩
  rw [SimpleGraph.Walk.darts_getElem_eq_getVert]
  rfl

/-- The entire old ray remains a ray after decreasing one of its edges.
Long prefixes containing the edge stay minimizing; their initial subpaths
give the assertion also before the modified edge. -/
theorem mem_rays_update_of_edge {ω : Config} (hω : IsMetricConfig ω)
    {e : Edge} {s : NNReal} (hs : s ≤ ω e)
    {v : ℤ × ℤ} {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v) {i : ℕ}
    (he : s(h i, h (i + 1)) = (e : Sym2 (ℤ × ℤ))) :
    h ∈ rays (Function.update ω e s) v := by
  apply R418.Trap.mem_rays_of_approx
  intro k
  obtain ⟨p, hp, hlen, hagree⟩ := R418.Trap.exists_walk_of_ray hh (max k (i + 1))
  have hip : i < p.length := by omega
  have hmem : (e : Sym2 (ℤ × ℤ)) ∈ p.edges := by
    rw [← he, ← hagree i (by omega), ← hagree (i + 1) (by omega)]
    exact edge_mem_of_getVert p hip
  exact ⟨h (max k (i + 1)), p,
    isGeodesic_update_of_mem_edges hs (Glue.isPath_of_isGeodesic hω.1 hp) hp hmem,
    by omega, fun j hj => hagree j (by omega)⟩

end AhlbergHoffman.A2.PartB.Transfer
