/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.DivGainAux5

/-!
# Helpers for P2-17: prefixes of the selected arm and the gain

The first `R + 1` vertices of the selected path form a countable partition of the environment space; on a
piece the first `R` upper-arm edges are fixed (`prefEdge`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The vertex `n` of a prefix. -/
def prefPt (R : ℕ) (π : Fin (R + 1) → ℤ × ℤ) (n : ℕ) : ℤ × ℤ := if h : n < R + 1 then π ⟨n, h⟩ else 0

open Classical in
/-- The `n`-th edge of a prefix (a default edge if the step is not an edge). -/
noncomputable def prefEdge (R : ℕ) (π : Fin (R + 1) → ℤ × ℤ) (n : ℕ) : Edge :=
  if h : grid.Adj (prefPt R π n) (prefPt R π (n + 1)) then ⟨s(prefPt R π n, prefPt R π (n + 1)), by simpa using h⟩
  else hEdge 0

/-- The prefix of the selected path read from the environment. -/
noncomputable def prefixOf (S : PertSetup μ D₀) (k : ℤ) (R : ℕ) (y : Config) : Fin (R + 1) → ℤ × ℤ :=
  fun n => S.selAt (S.J.site k) y (n : ℕ)

theorem measurable_prefixOf (S : PertSetup μ D₀) (hsel : ∀ n, Measurable fun ω => S.sel ω n) (k : ℤ)
    (R : ℕ) : Measurable (prefixOf S k R) := by
  refine measurable_pi_iff.2 fun n => ?_
  unfold prefixOf PertSetup.selAt
  have h1 : Measurable (R418.envAct (S.J.site k) : Config → Config) := (Shape.shift (S.J.site k)).measurable
  have h2 : Measurable fun y : Config => S.sel (R418.envAct (S.J.site k) y) ((n : ℕ) : ℤ) :=
    (hsel _).comp h1
  exact measurable_const.add h2

theorem prefPt_eq {S : PertSetup μ D₀} {k : ℤ} {R : ℕ} {y : Config}
    {π : Fin (R + 1) → ℤ × ℤ} (h : prefixOf S k R y = π) {n : ℕ} (hn : n ≤ R) :
    prefPt R π n = upperArm (S.selAt (S.J.site k) y) n := by
  unfold prefPt
  simp only [show n < R + 1 by omega, dite_true]
  rw [← h]; rfl

theorem prefEdge_eq {S : PertSetup μ D₀} {k : ℤ} {R : ℕ} {y : Config}
    {π : Fin (R + 1) → ℤ × ℤ} (h : prefixOf S k R y = π)
    (hadj : ∀ n, grid.Adj (upperArm (S.selAt (S.J.site k) y) n) (upperArm (S.selAt (S.J.site k) y) (n + 1)))
    {n : ℕ} (hn : n < R) : prefEdge R π n = armEdge _ hadj n := by
  unfold prefEdge
  have h1 := prefPt_eq h (n := n) (by omega)
  have h2 := prefPt_eq h (n := n + 1) (by omega)
  rw [dite_eq_left (show grid.Adj (prefPt R π n) (prefPt R π (n + 1)) by rw [h1, h2]; exact hadj n)]
  apply Subtype.ext
  simp only [armEdge, h1, h2]

end AhlbergHoffman.Bigeo.Part2
