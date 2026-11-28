/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.BinBoundAux7

/-!
# Helpers for the expected edge–label multiplicity: the per-bin bound for an edge at the origin
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem norm_le_one_of_adj_zero {w : ℤ × ℤ} (h : grid.Adj 0 w) : ‖w‖ ≤ 1 := by
  obtain ⟨j, hj⟩ := exists_stepVec_of_adj h
  rw [sub_zero] at hj
  subst hj
  fin_cases j <;> simp [stepVec, Prod.norm_def]

theorem coe_edgeShift_origin {e : Edge} {w : ℤ × ℤ} (he : (e : Sym2 (ℤ × ℤ)) = s(0, w)) (v : ℤ × ℤ) :
    ((Bridge.edgeShift v e : Edge) : Sym2 (ℤ × ℤ)) = s(v, w + v) := by
  rw [Bridge.coe_edgeShift, he]
  simp

theorem adj_of_coe_edge {e : Edge} {a b : ℤ × ℤ} (he : (e : Sym2 (ℤ × ℤ)) = s(a, b)) : grid.Adj a b := by
  have := e.2
  rw [he] at this
  exact (SimpleGraph.mem_edgeSet grid).1 this

theorem binSpacing_ge (J : Chart μ D₀) (H : ℕ) :
    (2 * (H : ℝ) + 3) / J.s + 3 ≤ (binSpacing J H : ℝ) := by
  unfold binSpacing
  push_cast
  have := Nat.le_ceil ((2 * (H : ℝ) + 3) / J.s)
  linarith

end AhlbergHoffman.Bigeo.Part2
