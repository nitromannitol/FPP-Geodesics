/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differences.StairSideWalksAuxGeometry

/-! Membership and separation of the three coordinate-segment walks. -/

@[expose] public section

open SimpleGraph

namespace AhlbergHoffman.Ordinary.StairSideWalksAux

def walks (A B C h k : ℤ) : Fin 3 → Planar.squareLattice.Walk (0, 0) (A, B) :=
  ![middle A B C, inner A B h, outer A B k]

def locus (A B C h k : ℤ) : Fin 3 → (ℤ × ℤ) → Prop :=
  ![middleLocus A B C, innerLocus A B h, outerLocus A B k]

theorem walks_support {A B C h k : ℤ} (hC : 0 ≤ C) (hCA : C ≤ A) (hB : 0 ≤ B)
    (i : Fin 3) {v : ℤ × ℤ} (hv : v ∈ (walks A B C h k i).support) :
    locus A B C h k i v := by
  fin_cases i
  · exact middle_support hC hCA hB hv
  · exact inner_support (by omega) hv
  · exact outer_support (by omega) hv

theorem locus_intersection {A B C h k : ℤ} (hC : 2 ≤ C) (hA : A = 2 * C) (hB : 0 ≤ B)
    (hhk : (h = B + 2 ∧ k = B + 3) ∨ (h = -2 ∧ k = -3))
    (i j : Fin 3) (hij : i ≠ j) {v : ℤ × ℤ}
    (hi : locus A B C h k i v) (hj : locus A B C h k j v) :
    (v.1 = 0 ∧ v.2 = 0) ∨ (v.1 = A ∧ v.2 = B) := by
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    dsimp [locus, middleLocus, innerLocus, outerLocus] at hi hj
    omega

theorem locus_upper (a : ℕ+) (b : ℕ) (i : Fin 3) {v : ℤ × ℤ}
    (hv : locus (4 * a) (4 * b) (2 * a) (4 * b + 2) (4 * b + 3) i v) :
    v ∈ stairUpper a b := by
  have ha := a.pos
  have hx : -1 ≤ v.1 ∧ v.1 ≤ 4 * a + 1 := by
    fin_cases i <;> dsimp [locus, middleLocus, innerLocus, outerLocus] at hv <;> omega
  have hm := (columns a b v.1 hx).1
  change stairMin a b v.1 ≤ v.2
  fin_cases i <;> dsimp [locus, middleLocus, innerLocus, outerLocus] at hv
  all_goals split_ifs at hm <;> omega

theorem locus_lower (a : ℕ+) (b : ℕ) (i : Fin 3) {v : ℤ × ℤ}
    (hv : locus (4 * a) (4 * b) (2 * a) (-2) (-3) i v) :
    v ∈ stairLower a b := by
  have ha := a.pos
  have hx : -1 ≤ v.1 ∧ v.1 ≤ 4 * a + 1 := by
    fin_cases i <;> dsimp [locus, middleLocus, innerLocus, outerLocus] at hv <;> omega
  have hM := (columns a b v.1 hx).2
  change v.2 ≤ stairMax a b v.1
  fin_cases i <;> dsimp [locus, middleLocus, innerLocus, outerLocus] at hv
  all_goals split_ifs at hM <;> omega

theorem walks_disjoint {A B C h k : ℤ} (hC : 2 ≤ C) (hA : A = 2 * C) (hB : 0 ≤ B)
    (hhk : (h = B + 2 ∧ k = B + 3) ∨ (h = -2 ∧ k = -3)) :
    ∀ i j, i ≠ j → ∀ e ∈ (walks A B C h k i).edges,
      e ∉ (walks A B C h k j).edges := by
  intro i j hij e hi hj
  induction e using Sym2.inductionOn with | _ u v =>
    have hu := locus_intersection hC hA hB hhk i j hij
      (walks_support (by omega) (by omega) hB i
        (Walk.fst_mem_support_of_mem_edges _ hi))
      (walks_support (by omega) (by omega) hB j
        (Walk.fst_mem_support_of_mem_edges _ hj))
    have hv := locus_intersection hC hA hB hhk i j hij
      (walks_support (by omega) (by omega) hB i
        (Walk.snd_mem_support_of_mem_edges _ hi))
      (walks_support (by omega) (by omega) hB j
        (Walk.snd_mem_support_of_mem_edges _ hj))
    have hadj := (walks A B C h k i).adj_of_mem_edges hi
    rw [Planar.squareLattice_adj_iff] at hadj
    omega

end AhlbergHoffman.Ordinary.StairSideWalksAux
