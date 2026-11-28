/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Defs
public import AhlbergHoffman.R418.Metric.PathEdges
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! # Boundary counts for disjoint finite paths and rays -/

@[expose] public section

open Set SimpleGraph

namespace AhlbergHoffman.A2.PartC.Packing

abbrev Vertex := ℤ × ℤ

def box (n : ℕ) : Finset Vertex :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

theorem mem_box {n : ℕ} {x : Vertex} :
    x ∈ box n ↔ max |x.1| |x.2| ≤ (n : ℤ) := by
  simp only [box, Finset.mem_product, Finset.mem_Icc, max_le_iff, abs_le]

theorem card_box (n : ℕ) : (box n).card = (2 * n + 1) ^ 2 := by
  simp only [box, Finset.card_product, Int.card_Icc]
  have h : (↑n + 1 - -(↑n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [h]
  ring

theorem box_mono {n m : ℕ} (h : n ≤ m) : box n ⊆ box m := by
  intro x hx
  rw [mem_box] at hx ⊢
  exact hx.trans (by exact_mod_cast h)

def boundary (n : ℕ) : Finset Vertex := box (n + 1) \ box n

theorem card_boundary (n : ℕ) : (boundary n).card = 8 * (n + 1) := by
  rw [boundary, Finset.card_sdiff_of_subset (box_mono (Nat.le_succ n)), card_box, card_box]
  have h : (2 * (n + 1) + 1) ^ 2 = (2 * n + 1) ^ 2 + 8 * (n + 1) := by ring
  rw [h, Nat.add_sub_cancel_left]

theorem adj_mem_box_succ {n : ℕ} {x y : Vertex} (hx : x ∈ box n)
    (hxy : grid.Adj x y) : y ∈ box (n + 1) := by
  rw [mem_box, max_le_iff, abs_le, abs_le] at hx ⊢
  rw [Glue.grid_eq_squareLattice, Planar.squareLattice_adj_iff] at hxy
  rcases hxy with h | h | h | h <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega

theorem getVert_mem_box {n : ℕ} {u v : Vertex} (p : grid.Walk u v)
    (hu : u ∈ box n) (j : ℕ) : p.getVert j ∈ box (n + j) := by
  induction j with
  | zero => simpa only [Nat.add_zero, Walk.getVert_zero] using hu
  | succ j ih =>
    by_cases hj : j < p.length
    · simpa only [Nat.add_assoc] using adj_mem_box_succ ih (p.adj_getVert_succ hj)
    · have he : p.getVert (j + 1) = p.getVert j := by
        rw [p.getVert_of_length_le (by omega), p.getVert_of_length_le (by omega)]
      rw [he]
      exact box_mono (by omega) ih

theorem exists_getVert_boundary {n : ℕ} {u v : Vertex} (p : grid.Walk u v)
    (hp : p.IsPath) (hu : u ∈ box n) (hl : (box n).card ≤ p.length) :
    ∃ j ≤ p.length, p.getVert j ∈ boundary n := by
  classical
  have hout : ∃ j ≤ p.length, p.getVert j ∉ box n := by
    by_contra hn
    have hin : ∀ j ≤ p.length, p.getVert j ∈ box n := by
      simpa only [not_exists, not_and, not_not] using hn
    have hs : p.support.toFinset ⊆ box n := by
      intro x hx
      obtain ⟨j, hj, hjl⟩ := Walk.mem_support_iff_exists_getVert.1 (List.mem_toFinset.1 hx)
      exact hj ▸ hin j hjl
    have hc := Finset.card_le_card hs
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hc
    omega
  let j := Nat.find hout
  have hj := Nat.find_spec hout
  have hj0 : 0 < j := by
    by_contra hn
    have : j = 0 := by omega
    apply hj.2
    change p.getVert j ∈ box n
    simpa only [this, Walk.getVert_zero] using hu
  have hprev : p.getVert (j - 1) ∈ box n := by
    have hn := Nat.find_min hout (show j - 1 < j by omega)
    exact of_not_not fun h => hn ⟨by omega, h⟩
  refine ⟨j, hj.1, Finset.mem_sdiff.2 ⟨?_, hj.2⟩⟩
  have he : j - 1 + 1 = j := by omega
  simpa only [he] using adj_mem_box_succ hprev (p.adj_getVert_succ (by omega))

theorem card_le_boundary {n k : ℕ} {u v : Fin k → Vertex}
    (p : ∀ i, grid.Walk (u i) (v i)) (hp : ∀ i, (p i).IsPath)
    (hu : ∀ i, u i ∈ box n) (hl : ∀ i, (box n).card ≤ (p i).length)
    (hd : Pairwise fun i j => Disjoint {x | x ∈ (p i).support} {x | x ∈ (p j).support}) :
    k ≤ 8 * (n + 1) := by
  classical
  choose j hjl hj using fun i => exists_getVert_boundary (p i) (hp i) (hu i) (hl i)
  have hi : Set.InjOn (fun i => (p i).getVert (j i)) (Finset.univ : Finset (Fin k)) := by
    intro i _ i' _ he
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) ((p i).getVert_mem_support _)
      (show (p i).getVert (j i) ∈ (p i').support by
        change (p i).getVert (j i) = (p i').getVert (j i') at he
        rw [he]
        exact (p i').getVert_mem_support _)
  have hc := Finset.card_le_card_of_injOn _ (fun i _ => hj i) hi
  simpa only [Finset.card_univ, Fintype.card_fin, card_boundary] using hc

end AhlbergHoffman.A2.PartC.Packing
