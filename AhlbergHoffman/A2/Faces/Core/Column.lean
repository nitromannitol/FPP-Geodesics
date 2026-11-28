/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Strip
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Data.Rat.Floor
public import AhlbergHoffman.Statements.Plane

/-!
# The square in signed axes and its projection onto a column

Part II, Section 5.2 and (5.5).
Take a signed coordinate unit vector `a`, `b = Rot a` and `|β| ≤ 1`. A site `x = j a + k b` projects to
`π x = (k - ⌊β j⌋) b` on the column through the origin.

* `columnProj a β x`: the projection `π x`, with `j = a · x`, `k = b · x`;
* `squarePerimeter a N`: the perimeter of `Q_N = [0, N]²` in the axes `a, b`, listed counterclockwise
  from the origin (`4 N` sites; consecutive entries and the closing pair are lattice neighbours).
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- The column projection `π x = (k - ⌊β j⌋) b` of `x = j a + k b`, `b = Rot a`
(Part II, Section 5.2). For a signed coordinate unit vector `a`, `j = a · x` and `k = b · x`. -/
noncomputable def columnProj (a : ℤ × ℤ) (β : ℝ) (x : ℤ × ℤ) : ℤ × ℤ :=
  (dotZ (rotZ a) x - ⌊β * (dotZ a x : ℝ)⌋) • rotZ a

/-- The perimeter of `Q_N = {j a + k b : 0 ≤ j, k ≤ N}` (`b = Rot a`), listed counterclockwise from the
origin: the bottom side `j a` (`0 ≤ j < N`), the right side `N a + k b`, the top side `(N - j) a + N b`
and the left side `(N - k) b`. -/
def squarePerimeter (a : ℤ × ℤ) (N : ℕ) : List (ℤ × ℤ) :=
  (List.range N).map (fun j : ℕ => (j : ℤ) • a) ++
    (List.range N).map (fun k : ℕ => (N : ℤ) • a + (k : ℤ) • rotZ a) ++
    (List.range N).map (fun j : ℕ => ((N : ℤ) - j) • a + (N : ℤ) • rotZ a) ++
    (List.range N).map (fun k : ℕ => ((N : ℤ) - k) • rotZ a)

/-- For the axis `a = (1, 0)` the column projection of `x` is `(0, x₂ - ⌊β x₁⌋)`. -/
@[simp] theorem columnProj_one_zero (β : ℝ) (x : ℤ × ℤ) :
    columnProj (1, 0) β x = (0, x.2 - ⌊β * (x.1 : ℝ)⌋) := by
  simp [columnProj, dotZ, rotZ]

/-- The column projection fixes the origin. -/
@[simp] theorem columnProj_zero (a : ℤ × ℤ) (β : ℝ) : columnProj a β 0 = 0 := by
  simp [columnProj, dotZ]

/-- For `β = 0` the column projection is the orthogonal one, `π x = (b · x) b`. -/
theorem columnProj_beta_zero (a x : ℤ × ℤ) : columnProj a 0 x = dotZ (rotZ a) x • rotZ a := by
  simp [columnProj]

/-- The perimeter of the empty square is empty. -/
@[simp] theorem squarePerimeter_zero (a : ℤ × ℤ) : squarePerimeter a 0 = [] := by
  simp [squarePerimeter]

/-- The perimeter of `Q_N` lists `4 N` sites. -/
@[simp] theorem squarePerimeter_length (a : ℤ × ℤ) (N : ℕ) :
    (squarePerimeter a N).length = 4 * N := by
  simp only [squarePerimeter, List.length_append, List.length_map, List.length_range]
  ring

/-- The origin is the first site of the perimeter of a nonempty square. -/
theorem zero_mem_squarePerimeter (a : ℤ × ℤ) {N : ℕ} (hN : 0 < N) : (0 : ℤ × ℤ) ∈ squarePerimeter a N := by
  simp only [squarePerimeter, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl ⟨0, hN, by simp⟩))

end AhlbergHoffman.A2
