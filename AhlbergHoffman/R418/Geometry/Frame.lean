/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic
public import AhlbergHoffman.Infra.Planar
public import AhlbergHoffman.Infra.Convex
public import AhlbergHoffman.Infra.RayGlue

/-!
# Lattice frames

By a lattice rotation we can use coordinates `(s, t)` with `S_ρ ⊂ {s > 0}`; both
coordinates are ordinary lattice coordinates. A *frame* is a lattice symmetry `R` of `ℤ²` (an
additive automorphism preserving adjacency) together with the orthonormal frame `e₁, e₂` of the
plane giving its coordinates: `s(z) = (R z).1 = ⟪e₁, z⟫` and `t(z) = (R z).2 = ⟪e₂, z⟫`. All
planar arguments are applied to the images `R ∘ g` of paths. Reflections are allowed: the flipped
frame (`t ↦ -t`) exchanges "above" and "below", so lower extremes are upper extremes of the flipped
frame.

* `AhlbergHoffman.R418.Frame`, `Frame.std`, `Frame.turn`, `Frame.flip`;
* `Frame.exists_pos_inner`: every set in a coordinate half-plane lies in `{⟪e₁, ·⟫ > 0}` for some
  frame.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418

/-- A **lattice frame**: an additive lattice symmetry `R` preserving adjacency, with the orthonormal
plane frame `e₁, e₂` giving its coordinates. -/
structure Frame where
  R : ℤ × ℤ ≃+ ℤ × ℤ
  adj_iff : ∀ x y, Planar.squareLattice.Adj (R x) (R y) ↔ Planar.squareLattice.Adj x y
  e₁ : Plane
  e₂ : Plane
  orth : Orthonormal ℝ ![e₁, e₂]
  fst_eq : ∀ z, ((R z).1 : ℝ) = inner ℝ e₁ (toPlane z)
  snd_eq : ∀ z, ((R z).2 : ℝ) = inner ℝ e₂ (toPlane z)

theorem orthonormal_pair_iff {a b : Plane} :
    Orthonormal ℝ ![a, b] ↔ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ inner ℝ a b = (0 : ℝ) := by
  rw [orthonormal_iff_ite]
  constructor
  · intro h
    have h00 := h 0 0
    have h11 := h 1 1
    have h01 := h 0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, Fin.zero_eq_one_iff,
      real_inner_self_eq_norm_sq] at h00 h11 h01
    refine ⟨?_, ?_, h01⟩
    · nlinarith [norm_nonneg a, sq_nonneg (‖a‖ - 1)]
    · nlinarith [norm_nonneg b, sq_nonneg (‖b‖ - 1)]
  · rintro ⟨ha, hb, hab⟩ i j
    fin_cases i <;> fin_cases j <;>
      simp [ha, hb, hab, real_inner_comm a b]

/-- The quarter turn `(a, b) ↦ (-b, a)`, additively. -/
def turnAdd : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun z := (-z.2, z.1)
  invFun z := (z.2, -z.1)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by simp [add_comm]

/-- The reflection `(a, b) ↦ (a, -b)`, additively. -/
def flipAdd : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun z := (z.1, -z.2)
  invFun z := (z.1, -z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by simp [add_comm]

@[simp] theorem turnAdd_apply (z : ℤ × ℤ) : turnAdd z = (-z.2, z.1) := rfl

@[simp] theorem flipAdd_apply (z : ℤ × ℤ) : flipAdd z = (z.1, -z.2) := rfl

namespace Frame

/-- The standard frame `R = id`, `e₁ = (1, 0)`, `e₂ = (0, 1)`. -/
noncomputable def std : Frame where
  R := AddEquiv.refl _
  adj_iff _ _ := Iff.rfl
  e₁ := EuclideanSpace.single 0 1
  e₂ := EuclideanSpace.single 1 1
  orth := by
    rw [orthonormal_pair_iff]
    refine ⟨by simp, by simp, ?_⟩
    rw [Convex.inner_eq]; simp
  fst_eq z := by rw [Convex.inner_eq]; simp [toPlane]
  snd_eq z := by rw [Convex.inner_eq]; simp [toPlane]

/-- The frame turned by a quarter turn: `s' = -t`, `t' = s`. -/
noncomputable def turn (F : Frame) : Frame where
  R := F.R.trans turnAdd
  adj_iff x y := by
    simp only [AddEquiv.trans_apply, turnAdd_apply]
    rw [← F.adj_iff x y, Planar.squareLattice_adj_iff, Planar.squareLattice_adj_iff]
    omega
  e₁ := -F.e₂
  e₂ := F.e₁
  orth := by
    obtain ⟨h1, h2, h12⟩ := orthonormal_pair_iff.1 F.orth
    rw [orthonormal_pair_iff]
    refine ⟨by rw [norm_neg, h2], h1, ?_⟩
    rw [inner_neg_left, real_inner_comm, h12, neg_zero]
  fst_eq z := by
    simp only [AddEquiv.trans_apply, turnAdd_apply, Int.cast_neg, inner_neg_left, F.snd_eq]
  snd_eq z := by simp only [AddEquiv.trans_apply, turnAdd_apply, F.fst_eq]

/-- The flipped frame: `s' = s`, `t' = -t`. -/
noncomputable def flip (F : Frame) : Frame where
  R := F.R.trans flipAdd
  adj_iff x y := by
    simp only [AddEquiv.trans_apply, flipAdd_apply]
    rw [← F.adj_iff x y, Planar.squareLattice_adj_iff, Planar.squareLattice_adj_iff]
    omega
  e₁ := F.e₁
  e₂ := -F.e₂
  orth := Convex.frame_neg F.orth
  fst_eq z := by simp only [AddEquiv.trans_apply, flipAdd_apply, F.fst_eq]
  snd_eq z := by
    simp only [AddEquiv.trans_apply, flipAdd_apply, Int.cast_neg, inner_neg_left, F.snd_eq]

variable (F : Frame)

theorem flip_R (z : ℤ × ℤ) : F.flip.R z = Planar.reflect (F.R z) := rfl

theorem flip_e₁ : F.flip.e₁ = F.e₁ := rfl

theorem flip_e₂ : F.flip.e₂ = -F.e₂ := rfl

theorem norm_e₁ : ‖F.e₁‖ = 1 := (orthonormal_pair_iff.1 F.orth).1

theorem norm_e₂ : ‖F.e₂‖ = 1 := (orthonormal_pair_iff.1 F.orth).2.1

theorem adj {x y : ℤ × ℤ} (h : Planar.squareLattice.Adj x y) :
    Planar.squareLattice.Adj (F.R x) (F.R y) := (F.adj_iff x y).2 h

theorem adj_grid {x y : ℤ × ℤ} (h : grid.Adj x y) :
    Planar.squareLattice.Adj (F.R x) (F.R y) :=
  F.adj (Glue.grid_eq_squareLattice ▸ h)

theorem injective : Function.Injective F.R := F.R.injective

/-- The image of a nearest-neighbour path is a nearest-neighbour path. -/
theorem adj_comp {g : ℕ → ℤ × ℤ} (hg : ∀ n, grid.Adj (g n) (g (n + 1))) (n : ℕ) :
    Planar.squareLattice.Adj ((F.R ∘ g) n) ((F.R ∘ g) (n + 1)) :=
  F.adj_grid (hg n)

theorem isRay_comp {g : ℕ → ℤ × ℤ} (hg : Planar.IsRay Planar.squareLattice g) :
    Planar.IsRay Planar.squareLattice (F.R ∘ g) :=
  ⟨fun n => F.adj (hg.adj n), F.injective.comp hg.injective⟩

theorem treeLike_comp {g h : ℕ → ℤ × ℤ} (hgh : Planar.TreeLike g h) :
    Planar.TreeLike (F.R ∘ g) (F.R ∘ h) := by
  intro i j hij
  obtain ⟨h1, h2⟩ := hgh i j (F.injective hij)
  exact ⟨h1, fun k hk => by simp [h2 k hk]⟩

theorem mem_range_comp_iff {g : ℕ → ℤ × ℤ} {z : ℤ × ℤ} :
    F.R z ∈ Set.range (F.R ∘ g) ↔ z ∈ Set.range g := by
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, F.injective hi⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩

theorem fst_add (x y : ℤ × ℤ) : (F.R (x + y)).1 = (F.R x).1 + (F.R y).1 := by
  rw [map_add]; rfl

theorem snd_add (x y : ℤ × ℤ) : (F.R (x + y)).2 = (F.R x).2 + (F.R y).2 := by
  rw [map_add]; rfl

/-- The three frames obtained by turning the standard frame cover the four coordinate half-planes:
any set on which a coordinate has a fixed sign lies in `{⟪e₁, ·⟫ > 0}` for one of them. -/
theorem exists_pos_inner {S : Set Plane} (i : Fin 2) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (h : ∀ u ∈ S, 0 < s * u i) : ∃ F : Frame, ∀ u ∈ S, 0 < inner ℝ F.e₁ u := by
  -- `std.e₁ = (1,0)`, `turn std = (0,-1)·`, ...
  have e_std : ∀ u : Plane, inner ℝ std.e₁ u = u 0 := fun u => by
    simp [std, Convex.inner_eq]
  have e_turn : ∀ u : Plane, inner ℝ (turn std).e₁ u = -u 1 := fun u => by
    simp [turn, std, Convex.inner_eq]
  have e_turn2 : ∀ u : Plane, inner ℝ (turn (turn std)).e₁ u = -u 0 := fun u => by
    simp [turn, std, Convex.inner_eq]
  have e_turn3 : ∀ u : Plane, inner ℝ (turn (turn (turn std))).e₁ u = u 1 := fun u => by
    simp [turn, std, Convex.inner_eq]
  fin_cases i <;> rcases hs with rfl | rfl
  · exact ⟨std, fun u hu => by rw [e_std]; simpa using h u hu⟩
  · exact ⟨turn (turn std), fun u hu => by rw [e_turn2]; simpa using h u hu⟩
  · exact ⟨turn (turn (turn std)), fun u hu => by rw [e_turn3]; simpa using h u hu⟩
  · exact ⟨turn std, fun u hu => by rw [e_turn]; simpa using h u hu⟩

end Frame

end AhlbergHoffman.R418
