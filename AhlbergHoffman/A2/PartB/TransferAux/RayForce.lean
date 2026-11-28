/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Force
public import AhlbergHoffman.A2.PartB.TransferAux.Limits

/-!
# Forward traversal of a decreased edge on the target ray

Step of the one-sided root transfer. The continuing excess forces use of the edge.
The old ray is preserved, and uniqueness of its simple minimizing segments
excludes reverse traversal by a new simple geodesic. The new edge weight may
be zero; no new metric-event assumption is needed.
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Transfer

theorem exists_segment_of_ray {ω : Config} {v : ℤ × ℤ} {h : ℕ → ℤ × ℤ}
    (hh : h ∈ rays ω v) {i j : ℕ} (hij : i ≤ j) :
    ∃ p : grid.Walk (h i) (h j), IsGeodesic ω p ∧ p.length = j - i ∧
      ∀ k ≤ j - i, p.getVert k = h (i + k) := by
  obtain ⟨p, hp, hlen, hagree⟩ :=
    R418.Trap.exists_walk_of_ray (R418.Trap.mem_rays_suffix hh i) (j - i)
  have heq : h (i + (j - i)) = h j := congrArg h (by omega)
  refine ⟨p.copy rfl heq, ?_, ?_, fun k hk => ?_⟩
  · change walkCost ω (p.copy rfl heq) = _
    rw [Glue.walkCost_copy, hp, heq]
  · rwa [SimpleGraph.Walk.length_copy]
  · rw [SimpleGraph.Walk.getVert_copy]
    exact hagree k hk

/-- The eligibility cutoff ensures the fixed old path to `h N` avoids `e`.
Its concatenation with the target-ray segment is a competitor using `e`
exactly once, whether or not that concatenation is simple. -/
theorem mem_edges_update_to_ray {ω : Config} (hω : IsMetricConfig ω)
    {e : Edge} {s : NNReal} {t δ : ℝ} (hδ : 0 < δ)
    (hheavy : t < (ω e : ℝ)) (hs : (s : ℝ) < t - δ)
    {v x : ℤ × ℤ} {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v)
    {N i J : ℕ} (hNi : N ≤ i) (hiJ : i < J)
    (he : s(h i, h (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    (hcut : ∀ z ∈ geoSet ω x (h N), passageTime ω v z < passageTime ω v (h i))
    (hex : (passageTime ω x (h N) : ℝ) + passageTime ω (h N) (h J) -
      passageTime ω x (h J) < δ / 2)
    {r : grid.Walk x (h J)} (hr : IsGeodesic (Function.update ω e s) r) :
    (e : Sym2 (ℤ × ℤ)) ∈ r.edges := by
  obtain ⟨p, hp, -⟩ := hω.2.2 x (h N)
  have havoid : (e : Sym2 (ℤ × ℤ)) ∉ p.edges := by
    intro hmem
    obtain ⟨l, hl, hle⟩ := R418.Trap.exists_getVert_of_mem_edges p hmem
    rw [← he] at hle
    have hmemv : h i ∈ p.support := by
      rcases Sym2.eq_iff.1 hle with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact SimpleGraph.Walk.mem_support_iff_exists_getVert.2 ⟨l, h1, hl.le⟩
      · exact SimpleGraph.Walk.mem_support_iff_exists_getVert.2 ⟨l + 1, h2, hl⟩
    exact (lt_irrefl _) (hcut (h i) ⟨p, hp, hmemv⟩)
  obtain ⟨b, hb, hblen, hbagree⟩ := exists_segment_of_ray hh (by omega : N ≤ J)
  have hmem : (e : Sym2 (ℤ × ℤ)) ∈ b.edges := by
    have hind : i - N < b.length := by omega
    have hmem := edge_mem_of_getVert b hind
    rw [hbagree (i - N) (by omega), hbagree (i - N + 1) (by omega)] at hmem
    have h1 : N + (i - N) = i := by omega
    have h2 : N + (i - N + 1) = i + 1 := by omega
    rwa [h1, h2, he] at hmem
  have hcount : (p.append b).edges.count (e : Sym2 (ℤ × ℤ)) = 1 := by
    rw [SimpleGraph.Walk.edges_append, List.count_append,
      List.count_eq_zero_of_not_mem havoid,
      List.count_eq_one_of_mem (Glue.isPath_of_isGeodesic hω.1 hb).edges_nodup hmem,
      zero_add]
  apply mem_edges_of_update_of_count hcount (r := r) _ hr
  rw [Glue.walkCost_append, NNReal.coe_add, hp, hb]
  linarith only [hex, hheavy, hs, hδ]

/-- A new simple geodesic to a later vertex of `h` cannot traverse `e`
backwards: its remaining segment would have to traverse `e` forward again. -/
theorem forward_of_mem_edges_update_to_ray {ω : Config} (hω : IsMetricConfig ω)
    {e : Edge} {s : NNReal} (hs : s ≤ ω e)
    {v x : ℤ × ℤ} {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v) {i J : ℕ}
    (hiJ : i < J) (he : s(h i, h (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    {r : grid.Walk x (h J)} (hrp : r.IsPath)
    (hr : IsGeodesic (Function.update ω e s) r) (hmem : (e : Sym2 (ℤ × ℤ)) ∈ r.edges) :
    ∃ l < r.length, r.getVert l = h i ∧ r.getVert (l + 1) = h (i + 1) := by
  obtain ⟨l, hl, hle⟩ := R418.Trap.exists_getVert_of_mem_edges r hmem
  rw [← he] at hle
  rcases Sym2.eq_iff.1 hle with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨l, hl, h1, h2⟩
  obtain ⟨p, hp, hlen, hagree⟩ := exists_segment_of_ray hh hiJ.le
  have hpmem : (e : Sym2 (ℤ × ℤ)) ∈ p.edges := by
    have hmem := edge_mem_of_getVert p (i := 0) (by omega)
    rw [hagree 0 (by omega), hagree 1 (by omega), Nat.add_zero, he] at hmem
    exact hmem
  let b : grid.Walk (h i) (h J) := (r.drop (l + 1)).copy h2 rfl
  have hbp : b.IsPath := by
    dsimp only [b]
    rw [SimpleGraph.Walk.isPath_copy]
    exact hrp.drop (l + 1)
  have hbg : IsGeodesic (Function.update ω e s) b := by
    change walkCost _ ((r.drop (l + 1)).copy h2 rfl) = _
    rw [Glue.walkCost_copy, R418.Trap.isGeodesic_drop hr (l + 1), h2]
  have hbeq := eq_of_isGeodesic_update_of_mem_edges hω.2.2 hs
    (Glue.isPath_of_isGeodesic hω.1 hp) hp hpmem hbp hbg
  have hblen := congrArg SimpleGraph.Walk.length hbeq
  dsimp only [b] at hblen
  rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length, hlen] at hblen
  have hget := congrArg (fun c : grid.Walk (h i) (h J) => c.getVert 1) hbeq
  dsimp only [b] at hget
  rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert,
    hagree 1 (by omega)] at hget
  have heq : l = l + 1 + 1 := hrp.getVert_injOn hl.le (by dsimp; omega) (h1.trans hget.symm)
  omega

end AhlbergHoffman.A2.PartB.Transfer
