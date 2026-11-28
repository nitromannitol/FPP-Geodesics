/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Rooted forest facts for the branch-vertex packing bound

The depth of a vertex is its distance from a chosen representative of its connected
component. Adjacent depths differ by one, and a vertex has at most one neighbour
of smaller depth. Consequently, a simple ray whose first step increases depth
continues to increase depth at every step.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartC.Branch

open SimpleGraph

variable {V : Type*} {H : SimpleGraph V}

/-- Every simple path in a forest has the length of the graph distance. -/
theorem path_length_eq_dist (hf : H.IsAcyclic) {x y : V} {p : H.Walk x y}
    (hp : p.IsPath) : p.length = H.dist x y := by
  obtain ⟨q, hq, hqd⟩ := p.reachable.exists_path_of_dist
  have e : p = q := Subtype.mk.inj (hf.subsingleton_path x y |>.elim ⟨p, hp⟩ ⟨q, hq⟩)
  exact e ▸ hqd

/-- At a fixed root, a vertex of a forest has at most one neighbour of smaller depth. -/
theorem lower_neighbor_unique (hf : H.IsAcyclic) {r x y z : V}
    (hr : H.Reachable r x) (hy : H.Adj y x) (hz : H.Adj z x)
    (hdy : H.dist r x = H.dist r y + 1) (hdz : H.dist r x = H.dist r z + 1) :
    y = z := by
  classical
  obtain ⟨p, hp, hpd⟩ := hr.exists_path_of_dist
  have mem_lower {v : V} (hv : H.Adj v x)
      (hdv : H.dist r x = H.dist r v + 1) : v ∈ p.support := by
    by_contra hn
    have hq := path_length_eq_dist hf (hp.concat hn hv.symm)
    rw [Walk.length_concat, hpd] at hq
    omega
  exact (hf.eq_penultimate_of_adj_end hp hy.symm (mem_lower hy hdy)).trans
    (hf.eq_penultimate_of_adj_end hp hz.symm (mem_lower hz hdz)).symm

/-- Distance from a chosen representative of each connected component. -/
noncomputable def depth (H : SimpleGraph V) (x : V) : ℕ :=
  H.dist (H.connectedComponentMk x).out x

theorem root_reachable (H : SimpleGraph V) (x : V) :
    H.Reachable (H.connectedComponentMk x).out x :=
  ConnectedComponent.exact (H.connectedComponentMk x).out_eq

theorem depth_adj (hf : H.IsAcyclic) {x y : V} (hxy : H.Adj x y) :
    depth H x = depth H y + 1 ∨ depth H y = depth H x + 1 := by
  have ec := ConnectedComponent.connectedComponentMk_eq_of_adj hxy
  simpa only [depth, ← ec] using
    hf.dist_eq_dist_add_one_of_adj_of_reachable (H.connectedComponentMk x).out hxy
      (root_reachable H x)

theorem depth_lower_unique (hf : H.IsAcyclic) {x y z : V}
    (hy : H.Adj y x) (hz : H.Adj z x)
    (hdy : depth H x = depth H y + 1) (hdz : depth H x = depth H z + 1) : y = z := by
  have ey := ConnectedComponent.connectedComponentMk_eq_of_adj hy
  have ez := ConnectedComponent.connectedComponentMk_eq_of_adj hz
  apply lower_neighbor_unique hf (root_reachable H x) hy hz
  · simpa only [depth, ey] using hdy
  · simpa only [depth, ez] using hdz

/-- A simple ray starting away from the root continues away from it. -/
theorem ray_depth_succ (hf : H.IsAcyclic) {g : ℕ → V}
    (hi : Function.Injective g) (ha : ∀ k, H.Adj (g k) (g (k + 1)))
    (hfirst : depth H (g 1) = depth H (g 0) + 1) :
    ∀ k, depth H (g (k + 1)) = depth H (g k) + 1 := by
  intro k
  induction k with
  | zero => exact hfirst
  | succ k ih =>
    rcases depth_adj hf (ha (k + 1)) with h | h
    · have e := depth_lower_unique hf (ha k) (ha (k + 1)).symm ih h
      have := hi e
      omega
    · exact h

/-- A vertex of degree at least three has two distinct neighbours farther from the root. -/
theorem exists_two_upper_neighbors (hf : H.IsAcyclic) (x : V)
    (hd : 3 ≤ (H.neighborSet x).ncard) :
    ∃ y z, H.Adj x y ∧ H.Adj x z ∧ y ≠ z ∧
      depth H y = depth H x + 1 ∧ depth H z = depth H x + 1 := by
  classical
  have hfin := Set.finite_of_ncard_pos (show 0 < (H.neighborSet x).ncard by omega)
  let N := hfin.toFinset
  let U := N.filter (fun y => depth H x < depth H y)
  have hlow : (N.filter (fun y => ¬depth H x < depth H y)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro y hy z hz
    obtain ⟨hyN, hylt⟩ := Finset.mem_filter.mp hy
    obtain ⟨hzN, hzlt⟩ := Finset.mem_filter.mp hz
    have hxy : H.Adj x y := hfin.mem_toFinset.mp hyN
    have hxz : H.Adj x z := hfin.mem_toFinset.mp hzN
    apply depth_lower_unique hf hxy.symm hxz.symm
    · rcases depth_adj hf hxy with h | h <;> omega
    · rcases depth_adj hf hxz with h | h <;> omega
  have hN : 3 ≤ N.card := by
    simpa only [N, ← Set.ncard_eq_toFinset_card _ hfin] using hd
  have hpart := N.card_filter_add_card_filter_not (fun y => depth H x < depth H y)
  have hU : 1 < U.card := by dsimp only [U]; omega
  obtain ⟨y, hy, z, hz, hne⟩ := Finset.one_lt_card.mp hU
  obtain ⟨hyN, hylt⟩ := Finset.mem_filter.mp hy
  obtain ⟨hzN, hzlt⟩ := Finset.mem_filter.mp hz
  have hxy : H.Adj x y := hfin.mem_toFinset.mp hyN
  have hxz : H.Adj x z := hfin.mem_toFinset.mp hzN
  refine ⟨y, z, hxy, hxz, hne, ?_, ?_⟩
  · rcases depth_adj hf hxy with h | h <;> omega
  · rcases depth_adj hf hxz with h | h <;> omega

/-- Two walks increasing depth have equal predecessors at any common vertex. -/
theorem eq_of_upward_meet (hf : H.IsAcyclic) {g h : ℕ → V}
    (hg : ∀ k, H.Adj (g k) (g (k + 1))) (hh : ∀ k, H.Adj (h k) (h (k + 1)))
    (hdg : ∀ k, depth H (g (k + 1)) = depth H (g k) + 1)
    (hdh : ∀ k, depth H (h (k + 1)) = depth H (h k) + 1)
    (k l a : ℕ) (he : g (k + a) = h (l + a)) : g k = h l := by
  induction a with
  | zero => simpa only [Nat.add_zero] using he
  | succ a ih =>
    have he' : g (k + a + 1) = h (l + a + 1) := by
      simpa only [Nat.add_assoc] using he
    apply ih
    apply depth_lower_unique hf (hg (k + a))
      (show H.Adj (h (l + a)) (g (k + a + 1)) by rw [he']; exact hh (l + a))
      (hdg (k + a))
    rw [he']
    exact hdh (l + a)

end AhlbergHoffman.A2.PartC.Branch
