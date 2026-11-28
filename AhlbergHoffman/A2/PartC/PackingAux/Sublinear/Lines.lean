/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.PackingAux.Sublinear.State

/-! # Two-sided geodesics in balanced directed records -/

@[expose] public section

open Set SimpleGraph

namespace AhlbergHoffman.A2.PartC.Packing

theorem successor_occupied {f : Field} (hout : ∀ x, OutUnique f x)
    (hb : ∀ x, Balanced f x) {x : Vertex} (hx : x ∈ occupied f) :
    x + displacement f x ∈ occupied f := by
  obtain ⟨k, hk⟩ := hx
  rw [displacement_eq (hout x) hk]
  apply (hb _).2
  refine ⟨k, ?_⟩
  simpa only [incoming, outgoing, add_sub_cancel_right] using hk

theorem predecessor_unique {f : Field} (hout : ∀ x, OutUnique f x)
    (hin : ∀ x, InUnique f x) (hb : ∀ x, Balanced f x) {x : Vertex}
    (hx : x ∈ occupied f) :
    ∃! y, y ∈ occupied f ∧ y + displacement f y = x := by
  obtain ⟨k, hk⟩ := (hb x).1 hx
  have hy : x - Planar.unitVec k ∈ occupied f := ⟨k, hk⟩
  refine ⟨x - Planar.unitVec k, ⟨hy, ?_⟩, ?_⟩
  · rw [displacement_eq (hout _) hk, sub_add_cancel]
  · rintro y ⟨⟨l, hl⟩, hyl⟩
    rw [displacement_eq (hout y) hl] at hyl
    have hyx : y = x - Planar.unitVec l := by rw [← hyl]; abel
    have hli : incoming f x l = true := by simpa only [incoming, outgoing, ← hyx] using hl
    have hlk := hin x l k hli hk
    simpa only [hlk] using hyx

theorem follows_raySegment {f : Field} {g : ℕ → Vertex}
    (ha : ∀ j, grid.Adj (g j) (g (j + 1)))
    (hf : ∀ j, f (g j, Planar.dirIndex (g (j + 1) - g j)) = true) (i n : ℕ) :
    Follows f (raySegment g ha i n) := by
  induction n with
  | zero => simp [Follows, raySegment]
  | succ n ih =>
    intro d hd
    simp only [raySegment, Walk.darts_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact ih d hd
    · exact hf (i + n)

theorem lines_of_constraints (ξ : State) (hout : ∀ x, OutUnique ξ.2 x)
    (hin : ∀ x, InUnique ξ.2 x) (hb : ∀ x, Balanced ξ.2 x)
    (hg : DirectedGeodesics ξ) :
    ∀ x ∈ occupied ξ.2, x + displacement ξ.2 x ∈ occupied ξ.2 ∧
      (∃! y, y ∈ occupied ξ.2 ∧ y + displacement ξ.2 y = x) ∧
      ∃ ℓ : ℤ → Vertex, IsBigeodesic ξ.1 ℓ ∧ ℓ 0 = x ∧
        ∀ i, ℓ i ∈ occupied ξ.2 ∧ ℓ (i + 1) = ℓ i + displacement ξ.2 (ℓ i) := by
  classical
  let S := occupied ξ.2
  let T : S → S := fun x => ⟨x + displacement ξ.2 x, successor_occupied hout hb x.property⟩
  have hbij : Function.Bijective T := by
    constructor
    · intro x y hxy
      have hxy' : (x : Vertex) + displacement ξ.2 x = y + displacement ξ.2 y :=
        congrArg Subtype.val hxy
      have hh := predecessor_unique hout hin hb (T x).property
      exact Subtype.ext (hh.unique ⟨x.property, rfl⟩ ⟨y.property, hxy'.symm⟩)
    · intro x
      obtain ⟨y, hy, -⟩ := predecessor_unique hout hin hb x.property
      exact ⟨⟨y, hy.1⟩, Subtype.ext hy.2⟩
  let e : Equiv.Perm S := Equiv.ofBijective T hbij
  intro x hx
  refine ⟨successor_occupied hout hb hx, predecessor_unique hout hin hb hx, ?_⟩
  let ℓ : ℤ → Vertex := fun i => ↑((e ^ i) ⟨x, hx⟩)
  have hs (i : ℤ) : ℓ (i + 1) = ℓ i + displacement ξ.2 (ℓ i) := by
    have he : e ^ (i + 1) = e * e ^ i := by
      rw [show i + 1 = 1 + i by omega, zpow_add, zpow_one]
    change ((e ^ (i + 1)) ⟨x, hx⟩).val = _
    rw [he, Equiv.Perm.mul_apply]
    rfl
  have ha (i : ℤ) : grid.Adj (ℓ i) (ℓ (i + 1)) := by
    obtain ⟨k, hk⟩ := ((e ^ i) ⟨x, hx⟩).property
    rw [hs, displacement_eq (hout _) hk, Glue.grid_eq_squareLattice]
    exact Planar.adj_iff_exists_unitVec.2 ⟨k, rfl⟩
  have hf (i : ℤ) : ξ.2 (ℓ i, Planar.dirIndex (ℓ (i + 1) - ℓ i)) = true := by
    obtain ⟨k, hk⟩ := ((e ^ i) ⟨x, hx⟩).property
    rw [hs, displacement_eq (hout _) hk, add_sub_cancel_left, Planar.dirIndex_unitVec]
    exact hk
  refine ⟨ℓ, ?_, ?_, fun i => ⟨((e ^ i) ⟨x, hx⟩).property, hs i⟩⟩
  · intro i
    have hadj (j : ℕ) : grid.Adj (ℓ (i + j)) (ℓ (i + (j + 1))) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using ha (i + j)
    refine ⟨hadj, fun a b => hg _ _ _ (follows_raySegment hadj (fun j => ?_) a b)⟩
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hf (i + j)
  · simp only [ℓ, zpow_zero, Equiv.Perm.one_apply]

end AhlbergHoffman.A2.PartC.Packing
