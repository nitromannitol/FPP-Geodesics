/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.PointReflection

/-!
# Mesh columns for the two applications of (5.1)

Path events with prescribed start and end sets, their splitting over the finitely many mesh columns
`h ∣ x`, and the counting of those columns.
-/

@[expose] public section

open MeasureTheory Set NNReal ENNReal

namespace AhlbergHoffman.Ordinary.TwoApplicationsAux

/-- The event of a path from the set `S` to the set `T`, inside `{|x| ≤ X, |r| ≤ Y}`, of defect `< -d`. -/
def pathEvent (m₀ a b X Y d : ℝ) (S T : Set (ℤ × ℤ)) : Set Config :=
  {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 ∈ S ∧ z l ∈ T ∧
    (∀ k ≤ l, |((z k).1 : ℝ)| ≤ X ∧ |R413.rc b (z k)| ≤ Y) ∧
    R413.segCost ω z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - d}

/-- The column `{x = i}` of the lattice. -/
def column (i : ℤ) : Set (ℤ × ℤ) := {v | v.1 = i}

/-- The mesh `{h ∣ x}` of columns. -/
def mesh (h : ℕ) : Set (ℤ × ℤ) := {v | (h : ℤ) ∣ v.1}

/-- A multiple `h * j` of the mesh size lying in `[-X, X]` has index `|j| ≤ ⌊X / h⌋₊`. -/
theorem abs_le_floor_of_abs_mul_le {h : ℕ} (hh : 1 ≤ h) {X : ℝ} {j : ℤ}
    (hj : |(((h : ℤ) * j : ℤ) : ℝ)| ≤ X) : |j| ≤ ((⌊X / h⌋₊ : ℕ) : ℤ) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have h1 : ((j.natAbs : ℕ) : ℝ) ≤ X / h := by
    rw [le_div_iff₀ hh']
    have : ((j.natAbs : ℕ) : ℝ) = |(j : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [this]
    push_cast at hj
    rw [abs_mul, abs_of_pos hh'] at hj
    linarith
  have h2 : j.natAbs ≤ ⌊X / h⌋₊ := Nat.le_floor h1
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2

/-- Splitting an event over the mesh columns of index at most `⌊X / h⌋₊`. -/
theorem measure_pathEvent_mesh_le_sum (P : Measure Config) {h : ℕ} (hh : 1 ≤ h)
    (m₀ a b X Y d : ℝ) (S : Set (ℤ × ℤ)) (X' : ℝ) (hX : X ≤ X') :
    P (pathEvent m₀ a b X Y d S (mesh h)) ≤
      ∑ j ∈ Finset.Icc (-((⌊X' / h⌋₊ : ℕ) : ℤ)) ((⌊X' / h⌋₊ : ℕ) : ℤ),
        P (pathEvent m₀ a b X Y d S (column ((h : ℤ) * j))) := by
  refine (measure_mono ?_).trans (measure_biUnion_finset_le _ _)
  rintro ω ⟨z, l, hz, h0, hl, hr, hd⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (z l).1 = (h : ℤ) * j := hl
  have hxl : |((z l).1 : ℝ)| ≤ X' := (hr l le_rfl).1.trans hX
  have hjmem : j ∈ Finset.Icc (-((⌊X' / h⌋₊ : ℕ) : ℤ)) ((⌊X' / h⌋₊ : ℕ) : ℤ) := by
    rw [Finset.mem_Icc, ← abs_le]
    apply abs_le_floor_of_abs_mul_le hh
    rw [← hj]
    exact hxl
  exact Set.mem_biUnion hjmem ⟨z, l, hz, h0, hj, hr, hd⟩

/-- A sum over the `2 N + 1` columns of index at most `N` of terms bounded by `δ`. -/
theorem sum_Icc_le (N : ℕ) (δ : ℝ≥0∞) (f : ℤ → ℝ≥0∞) (hf : ∀ j, f j ≤ δ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f j ≤ ((2 * N + 1 : ℕ) : ℝ≥0∞) * δ := by
  have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [Int.card_Icc]; omega
  calc ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f j
      ≤ ∑ _j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), δ := Finset.sum_le_sum fun j _ => hf j
    _ = ((2 * N + 1 : ℕ) : ℝ≥0∞) * δ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- Reflection and reversal, restated for path events. -/
theorem measure_pathEvent_neg (P : Measure Config) [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (m₀ a b X Y d : ℝ) (S T : Set (ℤ × ℤ)) :
    P (pathEvent m₀ a b X Y d S T) =
      P (pathEvent m₀ a b X Y d {v | -v ∈ T} {v | -v ∈ S}) :=
  measure_exists_isLPath_neg_eq P hP m₀ a b X Y d S T

end AhlbergHoffman.Ordinary.TwoApplicationsAux
