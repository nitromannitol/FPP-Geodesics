/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAuxPlanar
public import AhlbergHoffman.A2.PartA.NonAlternationAuxLines
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.A2.Faces.Core.Colors

/-!
# Rays from three corners of a face (helper)

Three disjoint planar rays start at three of the four corners of a unit face, in counterclockwise
order.  Each of the two outer rays is prefixed by the lattice edge to the middle corner; the three
resulting rays start at the middle corner and meet only there, so they form a rooted tree whose
planar order is read from the first digits of the ray codes.  The ends are in the same order as the
prefixed rays, since prefixing a ray does not change its end.
-/

@[expose] public section

open Set Filter

namespace AhlbergHoffman.A2.Faces

open AhlbergHoffman.Planar

/-- The ray `m, g 0, g 1, …`: the ray `g` with one extra initial vertex `m`. -/
def faceRaysCons (m : ℤ × ℤ) (g : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ :=
  fun n => if n = 0 then m else g (n - 1)

@[simp] theorem faceRaysCons_zero (m : ℤ × ℤ) (g : ℕ → ℤ × ℤ) : faceRaysCons m g 0 = m := by
  simp [faceRaysCons]

@[simp] theorem faceRaysCons_succ (m : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (n : ℕ) :
    faceRaysCons m g (n + 1) = g n := by
  simp [faceRaysCons]

/-- Prefixing a planar ray by an edge from a vertex it avoids gives a planar ray. -/
theorem isRay_faceRaysCons {m : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : Planar.IsRay squareLattice g)
    (hadj : squareLattice.Adj m (g 0)) (hoff : ∀ n, g n ≠ m) :
    Planar.IsRay squareLattice (faceRaysCons m g) := by
  refine ⟨fun n => ?_, fun i j he => ?_⟩
  · cases n with
    | zero => simpa using hadj
    | succ n => simpa using hg.adj n
  · cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        rw [faceRaysCons_zero, faceRaysCons_succ] at he
        exact absurd he.symm (hoff j)
    | succ i =>
      cases j with
      | zero =>
        rw [faceRaysCons_zero, faceRaysCons_succ] at he
        exact absurd he (hoff i)
      | succ j =>
        rw [faceRaysCons_succ, faceRaysCons_succ] at he
        rw [hg.injective he]

/-- Prefixing a ray does not change its tail. -/
theorem coalesce_faceRaysCons (m : ℤ × ℤ) (g : ℕ → ℤ × ℤ) : Coalesce (faceRaysCons m g) g :=
  ⟨1, 0, fun k => by rw [Nat.add_comm, faceRaysCons_succ, Nat.zero_add]⟩

/-- Cyclic order of the first digits of three codes gives the cyclic order of the codes. -/
theorem treeSBtw_of_cyc_turnDigit_zero {f₁ f₂ f₃ : ℕ → ℤ × ℤ}
    (h : Cyc (turnDigit f₁ 0) (turnDigit f₂ 0) (turnDigit f₃ 0)) : TreeSBtw f₁ f₂ f₃ := by
  have key : ∀ {f g : ℕ → ℤ × ℤ}, turnDigit f 0 < turnDigit g 0 → rayCode f < rayCode g :=
    fun hlt => (rayCode_lt_iff _ _).2 ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), hlt⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨key h1, key h2⟩
  · exact Or.inr (Or.inl ⟨key h1, key h2⟩)
  · exact Or.inr (Or.inr ⟨key h1, key h2⟩)

/-- The two directions other than `j` and `j + 1` lie counterclockwise between `j + 1` and `j`. -/
theorem cyc_succ_of_ne (j i : Fin 4) (h₁ : i ≠ j) (h₂ : i ≠ j + 1) : Cyc (j + 1) i j := by
  revert j i
  unfold Cyc
  decide

/-- **Core of the face order**: three disjoint planar rays, the middle one starting at `m`, the
first at `m + unitVec (j + 1)` and the last at `m + unitVec j`, have ends in counterclockwise
order. -/
theorem endsCCW_of_disjoint_planar_rays_middle {G₁ G₂ G₃ : ℕ → ℤ × ℤ}
    (h₁ : Planar.IsRay squareLattice G₁) (h₂ : Planar.IsRay squareLattice G₂)
    (h₃ : Planar.IsRay squareLattice G₃) (j : Fin 4)
    (e₁ : G₁ 0 = G₂ 0 + unitVec (j + 1)) (e₃ : G₃ 0 = G₂ 0 + unitVec j)
    (d₁₂ : Disjoint (range G₁) (range G₂)) (d₂₃ : Disjoint (range G₂) (range G₃))
    (d₁₃ : Disjoint (range G₁) (range G₃)) : EndsCCW G₁ G₂ G₃ := by
  have hm₁ : ∀ n, G₁ n ≠ G₂ 0 := fun n he => d₁₂.ne_of_mem ⟨n, rfl⟩ ⟨0, rfl⟩ he
  have hm₃ : ∀ n, G₃ n ≠ G₂ 0 := fun n he => d₂₃.ne_of_mem ⟨0, rfl⟩ ⟨n, rfl⟩ he.symm
  have hadj₁ : squareLattice.Adj (G₂ 0) (G₁ 0) := by
    rw [e₁]; exact adj_iff_exists_unitVec.2 ⟨_, rfl⟩
  have hadj₃ : squareLattice.Adj (G₂ 0) (G₃ 0) := by
    rw [e₃]; exact adj_iff_exists_unitVec.2 ⟨_, rfl⟩
  have hf₁ := isRay_faceRaysCons h₁ hadj₁ hm₁
  have hf₃ := isRay_faceRaysCons h₃ hadj₃ hm₃
  -- the first step of the middle ray avoids the two corners
  obtain ⟨i, hi⟩ := adj_iff_exists_unitVec.1 (h₂.adj 0)
  have hi₃ : i ≠ j := by
    rintro rfl
    exact d₂₃.ne_of_mem ⟨1, rfl⟩ ⟨0, rfl⟩ (hi.trans e₃.symm)
  have hi₁ : i ≠ j + 1 := by
    rintro rfl
    exact d₁₂.ne_of_mem ⟨0, rfl⟩ ⟨1, rfl⟩ (e₁.trans hi.symm)
  -- the three rays meet only at `m`
  have m₁₂ : ∀ a b, faceRaysCons (G₂ 0) G₁ a = G₂ b → a = 0 ∧ b = 0 := by
    intro a b he
    cases a with
    | zero =>
      rw [faceRaysCons_zero] at he
      exact ⟨rfl, (h₂.injective he).symm⟩
    | succ a =>
      rw [faceRaysCons_succ] at he
      exact absurd he (d₁₂.ne_of_mem ⟨a, rfl⟩ ⟨b, rfl⟩)
  have m₂₃ : ∀ a b, G₂ a = faceRaysCons (G₂ 0) G₃ b → a = 0 ∧ b = 0 := by
    intro a b he
    cases b with
    | zero =>
      rw [faceRaysCons_zero] at he
      exact ⟨h₂.injective he, rfl⟩
    | succ b =>
      rw [faceRaysCons_succ] at he
      exact absurd he (d₂₃.ne_of_mem ⟨a, rfl⟩ ⟨b, rfl⟩)
  have m₁₃ : ∀ a b, faceRaysCons (G₂ 0) G₁ a = faceRaysCons (G₂ 0) G₃ b → a = 0 ∧ b = 0 := by
    intro a b he
    cases a with
    | zero =>
      cases b with
      | zero => exact ⟨rfl, rfl⟩
      | succ b =>
        rw [faceRaysCons_zero, faceRaysCons_succ] at he
        exact absurd he.symm (hm₃ b)
    | succ a =>
      cases b with
      | zero =>
        rw [faceRaysCons_zero, faceRaysCons_succ] at he
        exact absurd he (hm₁ a)
      | succ b =>
        rw [faceRaysCons_succ, faceRaysCons_succ] at he
        exact absurd he (d₁₃.ne_of_mem ⟨a, rfl⟩ ⟨b, rfl⟩)
  have ne_of_meet : ∀ {a b : ℕ → ℤ × ℤ},
      (∀ k l, a k = b l → k = 0 ∧ l = 0) → a ≠ b := by
    intro a b h he
    have := (h 1 1 (congrFun he 1)).1
    omega
  have t₁₂ : TreeLike (faceRaysCons (G₂ 0) G₁) G₂ :=
    PartA.treeLike_of_meet_only_zero (by rw [faceRaysCons_zero]) m₁₂
  have t₂₃ : TreeLike G₂ (faceRaysCons (G₂ 0) G₃) :=
    PartA.treeLike_of_meet_only_zero (by rw [faceRaysCons_zero]) m₂₃
  have t₁₃ : TreeLike (faceRaysCons (G₂ 0) G₁) (faceRaysCons (G₂ 0) G₃) :=
    PartA.treeLike_of_meet_only_zero (by rw [faceRaysCons_zero, faceRaysCons_zero]) m₁₃
  -- the first digits are in cyclic order
  have hdig : Cyc (turnDigit (faceRaysCons (G₂ 0) G₁) 0) (turnDigit G₂ 0)
      (turnDigit (faceRaysCons (G₂ 0) G₃) 0) := by
    have d₁ : turnDigit (faceRaysCons (G₂ 0) G₁) 0 = j + 1 := by
      simp only [turnDigit, ite_true, faceRaysCons_zero, zero_add, faceRaysCons_succ, e₁,
        add_sub_cancel_left]
      exact dirIndex_unitVec _
    have d₃ : turnDigit (faceRaysCons (G₂ 0) G₃) 0 = j := by
      simp only [turnDigit, ite_true, faceRaysCons_zero, zero_add, faceRaysCons_succ, e₃,
        add_sub_cancel_left]
      exact dirIndex_unitVec _
    have d₂ : turnDigit G₂ 0 = i := by
      simp only [turnDigit, ite_true, zero_add, hi, add_sub_cancel_left]
      exact dirIndex_unitVec _
    rw [d₁, d₂, d₃]
    exact cyc_succ_of_ne j i hi₃ hi₁
  have htree := treeSBtw_of_cyc_turnDigit_zero hdig
  have hends : EndsCCW (faceRaysCons (G₂ 0) G₁) G₂ (faceRaysCons (G₂ 0) G₃) :=
    (PartA.endsCCW_iff_treeSBtw hf₁ h₂ hf₃ (by rw [faceRaysCons_zero])
      (by rw [faceRaysCons_zero, faceRaysCons_zero]) t₁₂ t₂₃ t₁₃ (ne_of_meet m₁₃)
      (ne_of_meet m₁₂) (ne_of_meet m₂₃)).2 htree
  exact PartA.endsCCW_of_coalesce hf₁ h₂ hf₃ h₁ h₂ h₃ (coalesce_faceRaysCons _ _)
    ⟨0, 0, fun _ => rfl⟩ (coalesce_faceRaysCons _ _) hends

/-- The corners of a unit face, as lattice unit-vector offsets of `z`. -/
theorem faceRaysAux_unitFace_eq (z : ℤ × ℤ) :
    unitFace z = [z, z + unitVec 0, z + unitVec 0 + unitVec 1, z + unitVec 1] := rfl

/-- A three-element sublist of a four-element list omits one entry. -/
theorem sublist_three_of_four {α : Type*} {a b c d x y w : α}
    (h : [x, y, w].Sublist [a, b, c, d]) :
    (x = a ∧ y = b ∧ w = c) ∨ (x = a ∧ y = b ∧ w = d) ∨ (x = a ∧ y = c ∧ w = d) ∨
      (x = b ∧ y = c ∧ w = d) := by
  simp [List.sublist_cons_iff] at h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3 | h3⟩⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
  · exact Or.inl ⟨h1, h2, h3⟩

/-- **Order of rays at three corners of a face** (planar version): three planar rays with pairwise
disjoint ranges that start at three of the four corners of a unit face, in counterclockwise order
of the face, have ends in counterclockwise order. -/
theorem endsCCW_of_disjoint_planar_rays_at_face {g₁ g₂ g₃ : ℕ → ℤ × ℤ} (z : ℤ × ℤ)
    (h₁ : Planar.IsRay squareLattice g₁) (h₂ : Planar.IsRay squareLattice g₂)
    (h₃ : Planar.IsRay squareLattice g₃) (hcorners : [g₁ 0, g₂ 0, g₃ 0].Sublist (unitFace z))
    (d₁₂ : Disjoint (range g₁) (range g₂)) (d₂₃ : Disjoint (range g₂) (range g₃))
    (d₁₃ : Disjoint (range g₁) (range g₃)) : EndsCCW g₁ g₂ g₃ := by
  rw [faceRaysAux_unitFace_eq] at hcorners
  rcases sublist_three_of_four hcorners with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ |
      ⟨a₁, a₂, a₃⟩
  · -- corners `z, z + (1, 0), z + (1, 1)`: the middle corner is the second one
    refine endsCCW_of_disjoint_planar_rays_middle h₁ h₂ h₃ 1 ?_ ?_ d₁₂ d₂₃ d₁₃
    · rw [a₁, a₂]; ext <;> simp [unitVec]
    · rw [a₃, a₂]
  · -- corners `z, z + (1, 0), z + (0, 1)`: the middle corner is the first one
    exact (endsCCW_of_disjoint_planar_rays_middle h₃ h₁ h₂ 0 (by rw [a₃, a₁]; simp [unitVec])
      (by rw [a₂, a₁]) d₁₃.symm d₁₂ d₂₃.symm).rotate
  · -- corners `z, z + (1, 1), z + (0, 1)`: the middle corner is the third one
    exact (endsCCW_of_disjoint_planar_rays_middle h₂ h₃ h₁ 3
      (by rw [a₂, a₃]; ext <;> simp [unitVec]) (by rw [a₁, a₃]; ext <;> simp [unitVec])
      d₂₃ d₁₃.symm d₁₂.symm).rotate.rotate
  · -- corners `z + (1, 0), z + (1, 1), z + (0, 1)`: the middle corner is the second one
    refine endsCCW_of_disjoint_planar_rays_middle h₁ h₂ h₃ 2 ?_ ?_ d₁₂ d₂₃ d₁₃
    · rw [a₁, a₂]; ext <;> simp [unitVec]
    · rw [a₃, a₂]; ext <;> simp [unitVec]

end AhlbergHoffman.A2.Faces
