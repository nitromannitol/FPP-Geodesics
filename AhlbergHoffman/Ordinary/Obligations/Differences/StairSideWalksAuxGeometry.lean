/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Staircase

/-! Coordinate descriptions of the three staircase-side walks. -/

@[expose] public section

open SimpleGraph

namespace AhlbergHoffman.Ordinary.StairSideWalksAux

theorem columns (a : ℕ+) (b : ℕ) (x : ℤ) (hx : -1 ≤ x ∧ x ≤ 4 * a + 1) :
    stairMin a b x = (if x ≤ 2 * a then 0 else 4 * (b : ℤ)) ∧
    stairMax a b x = (if x < 2 * a then 0 else 4 * (b : ℤ)) := by
  have ha := a.pos
  by_cases h0 : x < 0
  · have ex : x = (-1) * (4 * (a : ℤ)) + (4 * a - 1) := by omega
    rw [ex, stairMin_mul_add a b (-1) (4 * a - 1) (by omega) (by omega),
      stairMax_mul_add a b (-1) (4 * a - 1) (by omega) (by omega)]
    split_ifs <;> omega
  · by_cases hA : x < 4 * a
    · have ex : x = 0 * (4 * (a : ℤ)) + x := by omega
      have hm := stairMin_mul_add a b 0 x (by omega) hA
      have hM := stairMax_mul_add a b 0 x (by omega) hA
      simp only [zero_mul, zero_add] at hm hM
      exact ⟨hm, hM⟩
    · have ex : x = 1 * (4 * (a : ℤ)) + (x - 4 * a) := by omega
      have hm := stairMin_mul_add a b 1 (x - 4 * a) (by omega) (by omega)
      have hM := stairMax_mul_add a b 1 (x - 4 * a) (by omega) (by omega)
      rw [← ex] at hm hM
      split_ifs at hm hM ⊢ <;> omega

def middle (A B C : ℤ) : Planar.squareLattice.Walk (0, 0) (A, B) :=
  (Planar.hWalk 0 0 C).append ((Planar.vWalk C 0 B).append (Planar.hWalk B C A))

def inner (A B h : ℤ) : Planar.squareLattice.Walk (0, 0) (A, B) :=
  (Planar.vWalk 0 0 h).append ((Planar.hWalk h 0 A).append (Planar.vWalk A h B))

def outer (A B k : ℤ) : Planar.squareLattice.Walk (0, 0) (A, B) :=
  (Planar.hWalk 0 0 (-1)).append ((Planar.vWalk (-1) 0 k).append
    ((Planar.hWalk k (-1) (A + 1)).append ((Planar.vWalk (A + 1) k B).append
      (Planar.hWalk B (A + 1) A))))

def middleLocus (A B C : ℤ) (v : ℤ × ℤ) : Prop :=
  (v.2 = 0 ∧ 0 ≤ v.1 ∧ v.1 ≤ C) ∨
  (v.1 = C ∧ 0 ≤ v.2 ∧ v.2 ≤ B) ∨ (v.2 = B ∧ C ≤ v.1 ∧ v.1 ≤ A)

def innerLocus (A B h : ℤ) (v : ℤ × ℤ) : Prop :=
  (v.1 = 0 ∧ (0 ≤ v.2 ∧ v.2 ≤ h ∨ h ≤ v.2 ∧ v.2 ≤ 0)) ∨
  (v.2 = h ∧ 0 ≤ v.1 ∧ v.1 ≤ A) ∨
  (v.1 = A ∧ (h ≤ v.2 ∧ v.2 ≤ B ∨ B ≤ v.2 ∧ v.2 ≤ h))

def outerLocus (A B k : ℤ) (v : ℤ × ℤ) : Prop :=
  (v.2 = 0 ∧ -1 ≤ v.1 ∧ v.1 ≤ 0) ∨
  (v.1 = -1 ∧ (0 ≤ v.2 ∧ v.2 ≤ k ∨ k ≤ v.2 ∧ v.2 ≤ 0)) ∨
  (v.2 = k ∧ -1 ≤ v.1 ∧ v.1 ≤ A + 1) ∨
  (v.1 = A + 1 ∧ (k ≤ v.2 ∧ v.2 ≤ B ∨ B ≤ v.2 ∧ v.2 ≤ k)) ∨
  (v.2 = B ∧ A ≤ v.1 ∧ v.1 ≤ A + 1)

theorem middle_support {A B C : ℤ} (hC : 0 ≤ C) (hCA : C ≤ A) (hB : 0 ≤ B)
    {v : ℤ × ℤ} (hv : v ∈ (middle A B C).support) : middleLocus A B C v := by
  simp only [middle, Walk.mem_support_append_iff] at hv
  rcases hv with hv | hv | hv
  · have := Planar.mem_support_hWalk hv
    dsimp [middleLocus]; omega
  · have := Planar.mem_support_vWalk hv
    dsimp [middleLocus]; omega
  · have := Planar.mem_support_hWalk hv
    dsimp [middleLocus]; omega

theorem inner_support {A B h : ℤ} (hA : 0 ≤ A) {v : ℤ × ℤ}
    (hv : v ∈ (inner A B h).support) : innerLocus A B h v := by
  simp only [inner, Walk.mem_support_append_iff] at hv
  rcases hv with hv | hv | hv
  · exact Or.inl (Planar.mem_support_vWalk hv)
  · have := Planar.mem_support_hWalk hv
    dsimp [innerLocus]; omega
  · exact Or.inr (Or.inr (Planar.mem_support_vWalk hv))

theorem outer_support {A B k : ℤ} (hA : 0 ≤ A) {v : ℤ × ℤ}
    (hv : v ∈ (outer A B k).support) : outerLocus A B k v := by
  simp only [outer, Walk.mem_support_append_iff] at hv
  rcases hv with hv | hv | hv | hv | hv
  · have := Planar.mem_support_hWalk hv
    dsimp [outerLocus]; omega
  · exact Or.inr (Or.inl (Planar.mem_support_vWalk hv))
  · have := Planar.mem_support_hWalk hv
    dsimp [outerLocus]; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Planar.mem_support_vWalk hv))))
  · have := Planar.mem_support_hWalk hv
    dsimp [outerLocus]; omega

end AhlbergHoffman.Ordinary.StairSideWalksAux
