/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.PartB.TransferAux.Edge
public import AhlbergHoffman.R418.Trap.Walk

/-!
# Pathwise helpers for the edit step of the level argument

Deterministic facts on a metric configuration used by `update_mem_level_succ`
(Part III, Section 2):

* a geodesic through a vertex `a` is, from `a` on, the unique geodesic from `a`
  (`levelLowered_shift`);
* lowering an edge that lies in the deleted set does not decrease the deleted passage time
  (`levelLowered_deleted_le_update`);
* the prescribed geodesics through the selected ray stay geodesics after the edit
  (`levelLowered_prescribed`).
-/

public section

open scoped NNReal

namespace AhlbergHoffman.A2.Prescribed

/-- The suffix of a geodesic, transported to its actual starting vertex, is a geodesic. -/
theorem levelLowered_isGeodesic_drop_copy {ω : Config} {u v w : ℤ × ℤ} {p : grid.Walk u v}
    (hp : IsGeodesic ω p) (n : ℕ) (h : p.getVert n = w) :
    IsGeodesic ω ((p.drop n).copy h rfl) := by
  subst h
  exact R418.Trap.isGeodesic_drop hp n

/-- With unique geodesics, a geodesic through `a` at time `n` follows the geodesic from `a`
afterwards. -/
theorem levelLowered_shift {ω : Config}
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {a x z : ℤ × ℤ} {q : grid.Walk a z} {p : grid.Walk x z} (hq : IsGeodesic ω q)
    (hp : IsGeodesic ω p) (n : ℕ) (hn : p.getVert n = a) (hnl : n ≤ p.length) :
    p.length = n + q.length ∧ ∀ j, p.getVert (n + j) = q.getVert j := by
  have hr := levelLowered_isGeodesic_drop_copy hp n hn
  have hrq : (p.drop n).copy hn rfl = q := (hu a z).unique hr hq
  refine ⟨?_, fun j => ?_⟩
  · have := congrArg SimpleGraph.Walk.length hrq
    simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length] at this
    omega
  · have := congrArg (fun r => SimpleGraph.Walk.getVert r j) hrq
    simpa using this

/-- Lowering an edge that is already deleted cannot decrease the deleted passage time. -/
theorem levelLowered_deleted_le_update {ω : Config} {e : Edge} {s : ℝ≥0}
    (E : Set (Sym2 (ℤ × ℤ))) (he : (e : Sym2 (ℤ × ℤ)) ∈ E) (v z : ℤ × ℤ) :
    deletedPassageTime ω E v z ≤ deletedPassageTime (Function.update ω e s) E v z := by
  refine le_iInf₂ fun q hq => ?_
  have hc : walkCost (Function.update ω e s) q = walkCost ω q :=
    PartB.Transfer.walkCost_update_eq_of_not_mem_edges q (fun hm => hq _ hm he)
  rw [hc]
  exact deletedPassageTime_le_walkCost ω E q hq

/-- The edges of a walk following `g` up to its length lie among the edges of a longer walk
following `g`. -/
theorem levelLowered_edges_subset {u v w : ℤ × ℤ} {W : grid.Walk u v} {W' : grid.Walk u w}
    {g : ℕ → ℤ × ℤ} (hW : ∀ l ≤ W.length, g l = W.getVert l)
    (hW' : ∀ l ≤ W'.length, W'.getVert l = g l) (hle : W.length ≤ W'.length) :
    {f | f ∈ W.edges} ⊆ {f | f ∈ W'.edges} := by
  intro f
  refine Sym2.ind (fun x y hf => ?_) f
  rw [Set.mem_ofPred_eq, SimpleGraph.Walk.mk_mem_edges_iff_exists] at hf
  rw [Set.mem_ofPred_eq, SimpleGraph.Walk.mk_mem_edges_iff_exists]
  obtain ⟨j, hj, hjeq⟩ := hf
  refine ⟨j, by omega, ?_⟩
  rw [hW' j (by omega), hW' (j + 1) (by omega), hW j (by omega), hW (j + 1) (by omega)]
  exact hjeq

/-- A prescribed geodesic through `a` that follows the unique geodesic `p` from `a` (which follows
`g` past the edge `e = {g_i, g_{i+1}}`) uses `e`, stays a geodesic after lowering `e`, and
extends the longer prefix `xw ++ W'`. -/
theorem levelLowered_prescribed {ω : Config} (hω : IsMetricConfig ω) {e : Edge} {s : ℝ≥0}
    (hs : s ≤ ω e) {a a' a'' z x : ℤ × ℤ} (xw : grid.Walk x a) (W : grid.Walk a a')
    (W' : grid.Walk a a'') {g : ℕ → ℤ × ℤ} {i : ℕ} (hW'len : W'.length = i + 1)
    (hW'g : ∀ l ≤ i + 1, W'.getVert l = g l) (hei : s(g i, g (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    (p : grid.Walk a z) (hp : IsGeodesic ω p) (hplen : i + 1 < p.length)
    (hpg : ∀ l ≤ i + 1, p.getVert l = g l) (px : grid.Walk x z) (hpx : IsGeodesic ω px)
    (hlenx : (xw.append W).length < px.length)
    (hagx : ∀ l ≤ (xw.append W).length, px.getVert l = (xw.append W).getVert l) :
    IsGeodesic (Function.update ω e s) px ∧ (xw.append W').length < px.length ∧
      ∀ l ≤ (xw.append W').length, px.getVert l = (xw.append W').getVert l := by
  have hlen : (xw.append W).length = xw.length + W.length := SimpleGraph.Walk.length_append _ _
  have hlen' : (xw.append W').length = xw.length + (i + 1) := by
    rw [SimpleGraph.Walk.length_append, hW'len]
  have hn : px.getVert xw.length = a := by
    rw [hagx xw.length (by omega)]
    simp [SimpleGraph.Walk.getVert_append]
  obtain ⟨hlx, hsh⟩ := levelLowered_shift hω.2.2 hp hpx xw.length hn (by omega)
  have hshg : ∀ j ≤ i + 1, px.getVert (xw.length + j) = g j := fun j hj => by
    rw [hsh j, hpg j hj]
  have hmem : (e : Sym2 (ℤ × ℤ)) ∈ px.edges := by
    have := PartB.Transfer.edge_mem_of_getVert px (i := xw.length + i) (by omega)
    rwa [hshg i (by omega), show xw.length + i + 1 = xw.length + (i + 1) by omega,
      hshg (i + 1) le_rfl, hei] at this
  refine ⟨PartB.Transfer.isGeodesic_update_of_mem_edges hs
    (Glue.isPath_of_isGeodesic hω.1 hpx) hpx hmem, by omega, fun l hl => ?_⟩
  by_cases hlt : l < xw.length
  · rw [hagx l (by omega)]
    simp [SimpleGraph.Walk.getVert_append, hlt]
  · obtain ⟨j, rfl⟩ : ∃ j, l = xw.length + j := ⟨l - xw.length, by omega⟩
    rw [hshg j (by omega)]
    simp [SimpleGraph.Walk.getVert_append, hlt, hW'g j (by omega)]

end AhlbergHoffman.A2.Prescribed
