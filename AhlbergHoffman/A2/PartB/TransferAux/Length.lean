/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Edge

/-!
# Length after changing one edge

Step of the one-sided root transfer. A new simple geodesic either avoids the
decreased edge and was an old geodesic, or splits into two old geodesic
pieces and that edge. Thus the old box bound `L n` becomes `2 L n + 1`.
This is a deterministic consequence of the event in A2 (vi).
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Transfer

theorem not_mem_edges_take_drop {u z : ℤ × ℤ} {p : grid.Walk u z}
    (hp : p.IsPath) {e : Edge} {l : ℕ} (hl : l < p.length)
    (he : s(p.getVert l, p.getVert (l + 1)) = (e : Sym2 (ℤ × ℤ))) :
    (e : Sym2 (ℤ × ℤ)) ∉ (p.take l).edges ∧
      (e : Sym2 (ℤ × ℤ)) ∉ (p.drop (l + 1)).edges := by
  have hle : l < p.edges.length := by simpa only [SimpleGraph.Walk.length_edges] using hl
  have hval : p.edges[l] = (e : Sym2 (ℤ × ℤ)) := by
    rw [SimpleGraph.Walk.getElem_edges_eq_edge_getElem_darts,
      SimpleGraph.Walk.darts_getElem_eq_getVert]
    exact he
  have ht : (e : Sym2 (ℤ × ℤ)) ∈ p.edges.take (l + 1) :=
    List.mem_take_iff_getElem.2 ⟨l, by omega, hval⟩
  have hd : (e : Sym2 (ℤ × ℤ)) ∈ p.edges.drop l :=
    List.mem_drop_iff_getElem.2 ⟨0, by omega, by simpa only [Nat.add_zero] using hval⟩
  rw [SimpleGraph.Walk.edges_take, SimpleGraph.Walk.edges_drop]
  exact ⟨fun hm => List.disjoint_take_drop hp.edges_nodup le_rfl hm hd,
    fun hm => List.disjoint_take_drop hp.edges_nodup le_rfl ht hm⟩

theorem length_le_update {ω : Config} {e : Edge} {s : NNReal} (hs : s ≤ ω e)
    {n : ℕ} {L : ℝ}
    (hbound : ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ n → max |y.1| |y.2| ≤ n →
      ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * n)
    (hebox : ∀ z ∈ (e : Sym2 (ℤ × ℤ)), max |z.1| |z.2| ≤ n)
    {x y : ℤ × ℤ} (hx : max |x.1| |x.2| ≤ n) (hy : max |y.1| |y.2| ≤ n)
    {p : grid.Walk x y} (hp : p.IsPath) (hg : IsGeodesic (Function.update ω e s) p)
    (hL : 0 ≤ L) : (p.length : ℝ) ≤ 2 * L * n + 1 := by
  by_cases hmem : (e : Sym2 (ℤ × ℤ)) ∈ p.edges
  · obtain ⟨l, hl, hle⟩ := R418.Trap.exists_getVert_of_mem_edges p hmem
    obtain ⟨hpre, hsuf⟩ := not_mem_edges_take_drop hp hl hle
    have hxl : max |(p.getVert l).1| |(p.getVert l).2| ≤ (n : ℤ) := by
      apply hebox
      rw [← hle]
      simp only [Sym2.mem_iff, true_or]
    have hyl : max |(p.getVert (l + 1)).1| |(p.getVert (l + 1)).2| ≤ (n : ℤ) := by
      apply hebox
      rw [← hle]
      simp only [Sym2.mem_iff, or_true]
    have h1 := hbound x (p.getVert l) hx hxl (p.take l) (hp.take l)
      (isGeodesic_of_update_of_not_mem_edges hs (R418.Trap.isGeodesic_take hg l) hpre)
    have h2 := hbound (p.getVert (l + 1)) y hyl hy (p.drop (l + 1)) (hp.drop (l + 1))
      (isGeodesic_of_update_of_not_mem_edges hs (R418.Trap.isGeodesic_drop hg (l + 1)) hsuf)
    rw [SimpleGraph.Walk.take_length, min_eq_left hl.le] at h1
    rw [SimpleGraph.Walk.drop_length] at h2
    have hlen : p.length = l + 1 + (p.length - (l + 1)) := by omega
    have hlen' : (p.length : ℝ) = l + 1 + (p.length - (l + 1) : ℕ) := by exact_mod_cast hlen
    linarith only [h1, h2, hlen']
  · have h1 := hbound x y hx hy p hp (isGeodesic_of_update_of_not_mem_edges hs hg hmem)
    have hnonneg : 0 ≤ L * n := mul_nonneg hL (Nat.cast_nonneg n)
    linarith only [h1, hnonneg]

end AhlbergHoffman.A2.PartB.Transfer
