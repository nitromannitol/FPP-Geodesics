/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Network.Animal
public import AhlbergHoffman.Infra.Planar.Winding

/-!
# Filled sets

For a set `B` of vertices of `ℤ²`, a vertex *escapes* `B` if nearest-neighbour walks avoiding `B`
lead from it to vertices arbitrarily far away. The *filled set* `fill B` (written `B̄`) is the set
of vertices that do not escape; for finite `B` it is `B` together with the finite components of
`ℤ² ∖ B`.

* `subset_fill`, `Escapes.of_adj`, `Escapes.of_walk`: escaping is inherited along walks
  avoiding `B`;
* `mem_of_mem_fill_of_notMem_fill`: a vertex of `fill B` adjacent to a vertex outside it lies in
  `B` (the boundary of a filled set belongs to `B`);
* `fill_subset_box`: `fill B` lies in every coordinate rectangle containing `B`;
* `exists_walk_to_boundary`: for finite `B`, every vertex of `fill B` is joined inside `fill B` to
  a vertex of `B`.

All walks are walks of the square lattice `Planar.squareLattice` (equal to `grid`).
-/

@[expose] public section

open SimpleGraph Set

namespace AhlbergHoffman.R413

open AhlbergHoffman.Planar

/-- `x` escapes `B`: walks avoiding `B` lead from `x` to vertices arbitrarily far away. -/
def Escapes (B : Set (ℤ × ℤ)) (x : ℤ × ℤ) : Prop :=
  ∀ n : ℤ, ∃ (y : ℤ × ℤ) (w : squareLattice.Walk x y), n ≤ max |y.1| |y.2| ∧
    ∀ u ∈ w.support, u ∉ B

/-- **The filled set** `B̄`: the vertices that do not escape `B`. -/
def fill (B : Set (ℤ × ℤ)) : Set (ℤ × ℤ) := {x | ¬ Escapes B x}

variable {B : Set (ℤ × ℤ)}

theorem subset_fill (B : Set (ℤ × ℤ)) : B ⊆ fill B := fun x hx hesc => by
  obtain ⟨y, w, -, hw⟩ := hesc 0
  exact hw x w.start_mem_support hx

theorem notMem_of_escapes {x : ℤ × ℤ} (h : Escapes B x) : x ∉ B := fun hx => subset_fill B hx h

theorem escapes_of_notMem_fill {x : ℤ × ℤ} (h : x ∉ fill B) : Escapes B x := not_not.1 h

theorem Escapes.of_adj {x y : ℤ × ℤ} (hx : Escapes B x) (hxy : squareLattice.Adj y x)
    (hy : y ∉ B) : Escapes B y := by
  intro n
  obtain ⟨z, w, hn, hw⟩ := hx n
  refine ⟨z, Walk.cons hxy w, hn, fun u hu => ?_⟩
  rw [Walk.support_cons, List.mem_cons] at hu
  rcases hu with rfl | hu
  · exact hy
  · exact hw u hu

/-- Every vertex of a walk avoiding `B` that ends at an escaping vertex escapes. -/
theorem Escapes.of_walk {x y : ℤ × ℤ} (w : squareLattice.Walk y x) (hx : Escapes B x)
    (hw : ∀ u ∈ w.support, u ∉ B) : ∀ u ∈ w.support, Escapes B u := by
  induction w with
  | nil =>
    intro u hu
    rw [Walk.support_nil, List.mem_singleton] at hu
    exact hu ▸ hx
  | @cons a b c h p ih =>
    have ih' := ih hx fun u hu => hw u (by simp [hu])
    intro u hu
    rw [Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact (ih' b p.start_mem_support).of_adj h (hw u (by simp))
    · exact ih' u hu

/-- The boundary of a filled set belongs to the set. -/
theorem mem_of_mem_fill_of_notMem_fill {x y : ℤ × ℤ} (hx : x ∈ fill B) (hy : y ∉ fill B)
    (hxy : squareLattice.Adj x y) : x ∈ B := by
  by_contra hxB
  exact hx ((escapes_of_notMem_fill hy).of_adj hxy hxB)

/-! ### Straight walks -/

theorem escapes_right {x : ℤ × ℤ} (hx : ∀ u ∈ B, u.1 < x.1) : Escapes B x := by
  intro n
  set m := |n| + |x.1| with hm
  have h1 := neg_abs_le x.1
  have h2 := le_abs_self n
  have h3 := le_abs_self (x.1 + m)
  have h4 := abs_nonneg n
  have h5 : 0 ≤ m := by positivity
  refine ⟨(x.1 + m, x.2), hWalk x.2 x.1 (x.1 + m), ?_, fun u hu huB => ?_⟩
  · exact le_trans (by linarith) (le_max_left _ _)
  · obtain ⟨-, h⟩ := mem_support_hWalk hu
    have := hx u huB
    rcases h with h | h <;> linarith [h.1, h.2]

theorem escapes_left {x : ℤ × ℤ} (hx : ∀ u ∈ B, x.1 < u.1) : Escapes B x := by
  intro n
  set m := |n| + |x.1| with hm
  have h1 := le_abs_self x.1
  have h2 := le_abs_self n
  have h3 := neg_abs_le (x.1 - m)
  have h4 := abs_nonneg n
  have h5 : 0 ≤ m := by positivity
  refine ⟨(x.1 - m, x.2), hWalk x.2 x.1 (x.1 - m), ?_, fun u hu huB => ?_⟩
  · exact le_trans (by linarith) (le_max_left _ _)
  · obtain ⟨-, h⟩ := mem_support_hWalk hu
    have := hx u huB
    rcases h with h | h <;> linarith [h.1, h.2]

theorem escapes_up {x : ℤ × ℤ} (hx : ∀ u ∈ B, u.2 < x.2) : Escapes B x := by
  intro n
  set m := |n| + |x.2| with hm
  have h1 := neg_abs_le x.2
  have h2 := le_abs_self n
  have h3 := le_abs_self (x.2 + m)
  have h4 := abs_nonneg n
  have h5 : 0 ≤ m := by positivity
  refine ⟨(x.1, x.2 + m), vWalk x.1 x.2 (x.2 + m), ?_, fun u hu huB => ?_⟩
  · exact le_trans (by linarith) (le_max_right _ _)
  · obtain ⟨-, h⟩ := mem_support_vWalk hu
    have := hx u huB
    rcases h with h | h <;> linarith [h.1, h.2]

theorem escapes_down {x : ℤ × ℤ} (hx : ∀ u ∈ B, x.2 < u.2) : Escapes B x := by
  intro n
  set m := |n| + |x.2| with hm
  have h1 := le_abs_self x.2
  have h2 := le_abs_self n
  have h3 := neg_abs_le (x.2 - m)
  have h4 := abs_nonneg n
  have h5 : 0 ≤ m := by positivity
  refine ⟨(x.1, x.2 - m), vWalk x.1 x.2 (x.2 - m), ?_, fun u hu huB => ?_⟩
  · exact le_trans (by linarith) (le_max_right _ _)
  · obtain ⟨-, h⟩ := mem_support_vWalk hu
    have := hx u huB
    rcases h with h | h <;> linarith [h.1, h.2]

/-- The filled set lies in every coordinate rectangle containing `B`. -/
theorem fill_subset_box {a c : ℤ × ℤ}
    (hB : ∀ u ∈ B, a.1 ≤ u.1 ∧ u.1 ≤ c.1 ∧ a.2 ≤ u.2 ∧ u.2 ≤ c.2) {x : ℤ × ℤ}
    (hx : x ∈ fill B) : a.1 ≤ x.1 ∧ x.1 ≤ c.1 ∧ a.2 ≤ x.2 ∧ x.2 ≤ c.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra h <;> push Not at h <;> apply hx
  · exact escapes_left fun u hu => by have := hB u hu; omega
  · exact escapes_right fun u hu => by have := hB u hu; omega
  · exact escapes_down fun u hu => by have := hB u hu; omega
  · exact escapes_up fun u hu => by have := hB u hu; omega

/-- A finite set lies in a coordinate rectangle. -/
theorem exists_box_of_finite (hB : B.Finite) :
    ∃ a c : ℤ × ℤ, ∀ u ∈ B, a.1 ≤ u.1 ∧ u.1 ≤ c.1 ∧ a.2 ≤ u.2 ∧ u.2 ≤ c.2 := by
  obtain ⟨M, hM⟩ := (hB.image fun u => max |u.1| |u.2|).bddAbove
  refine ⟨(-M, -M), (M, M), fun u hu => ?_⟩
  have : max |u.1| |u.2| ≤ M := hM ⟨u, hu, rfl⟩
  have h1 := le_max_left |u.1| |u.2|
  have h2 := le_max_right |u.1| |u.2|
  simp only
  constructor <;> [skip; constructor <;> [skip; constructor]] <;>
    cases abs_cases u.1 <;> cases abs_cases u.2 <;> omega

/-- For finite `B`, every vertex of `fill B` is joined, by a walk inside `fill B`, to a vertex of
`B`. -/
theorem exists_walk_to_boundary (hB : B.Finite) {x : ℤ × ℤ} (hx : x ∈ fill B) :
    ∃ (b : ℤ × ℤ) (w : squareLattice.Walk x b), b ∈ B ∧ ∀ u ∈ w.support, u ∈ fill B := by
  obtain ⟨a, c, hac⟩ := exists_box_of_finite hB
  -- the walk to the right beyond the box
  set N : ℕ := (c.1 + 1 - x.1).toNat with hN
  set f : ℕ → ℤ × ℤ := fun n => (x.1 + n, x.2) with hf
  have hfadj : ∀ n, squareLattice.Adj (f n) (f (n + 1)) := fun n => by
    have := adj_add_one_fst (f n)
    simpa [hf, add_assoc] using this
  have hfar : f N ∉ fill B := fun h => by
    have h1 : x.1 + (N : ℤ) ≤ c.1 := (fill_subset_box hac h).2.1
    have h2 : c.1 + 1 - x.1 ≤ (N : ℤ) := by rw [hN]; exact Int.self_le_toNat _
    omega
  -- the first index outside `fill B`
  have hex : ∃ n, f n ∉ fill B := ⟨N, hfar⟩
  classical
  set k := Nat.find hex with hk
  have hk0 : k ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hk, h0] at this
    exact this (by simpa [hf] using hx)
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hin : ∀ j ≤ k', f j ∈ fill B := fun j hj => not_not.1 (Nat.find_min hex (by omega))
  have hout : f (k' + 1) ∉ fill B := by
    have := Nat.find_spec hex
    rw [← hk, hk'] at this
    exact this
  refine ⟨f k', (seqWalk f hfadj 0 k').copy (by simp [hf]) (by simp), ?_, fun u hu => ?_⟩
  · exact mem_of_mem_fill_of_notMem_fill (hin k' le_rfl) hout (hfadj k')
  · rw [Walk.support_copy, mem_support_seqWalk_iff] at hu
    obtain ⟨j, hj, rfl⟩ := hu
    simpa using hin j hj

end AhlbergHoffman.R413
