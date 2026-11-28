/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.WindowVertices
public import AhlbergHoffman.Strict.Roads.IntervalDefect
public import AhlbergHoffman.Strict.Roads.RouteComparison
import AhlbergHoffman.Infra.RayGlue
import AhlbergHoffman.R413.Chunk.Corner
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks

/-! # Defects of finite physical portions of a road

The whole-occurrence cost is
the fractional cost at integer parameters. Every forward subwalk
therefore pays at most the containing finite sum of period defects.
-/

@[expose] public noncomputable section

open SimpleGraph

namespace AhlbergHoffman.Strict.Roads

open R415.P1

theorem sum_range_integerPrimitive (w : ℤ → ℝ) (a : ℤ) (m : ℕ) :
    (∑ j ∈ Finset.range m, w (a + j)) =
      integerPrimitive w (a + m) - integerPrimitive w a := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero, sub_self]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, integerPrimitive_add_one]
    ring

theorem occurrenceWalk_cost (ω : Config) (R : ParametrizedWalk) (a : ℤ) (m : ℕ) :
    (walkCost ω (occurrenceWalk R a m) : ℝ) =
      costPrimitive ω R (a + m) - costPrimitive ω R a := by
  rw [R413.walkCost_eq_sum, occurrenceWalk_length]
  have he : (∑ j ∈ Finset.range m,
      (ω (R413.toEdge ((occurrenceWalk R a m).getVert j)
        ((occurrenceWalk R a m).getVert (j + 1))) : ℝ)) =
      ∑ j ∈ Finset.range m, (ω ⟨s(R.1.1 (a + j), R.1.1 (a + j + 1)), R.2.1 _⟩ : ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjm := Finset.mem_range.mp hj
    rw [occurrenceWalk_getVert R a m j hjm.le,
      occurrenceWalk_getVert R a m (j + 1) hjm]
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, R413.toEdge_dart (R.2.1 _)]
  rw [he]
  exact sum_range_integerPrimitive
    (fun k => (ω ⟨s(R.1.1 k, R.1.1 (k + 1)), R.2.1 k⟩ : ℝ)) a m

theorem occurrenceWalk_defect (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω : Config) (R : ParametrizedWalk) (a : ℤ) (m : ℕ) :
    walkDefect B ω (occurrenceWalk R a m) = intervalDefect B ω R a (a + m : ℤ) := by
  have ham : (a : ℝ) ≤ (a + m : ℤ) := by exact_mod_cast (show a ≤ a + m by omega)
  rw [intervalDefect_eq_primitive B ω R ham]
  simp only [defectPrimitive, interpolateSequence_int, walkDefect, occurrenceWalk_cost]
  ring

theorem walkDefect_append (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω : Config) {u v w : ℤ × ℤ} (p : grid.Walk u v) (q : grid.Walk v w) :
    walkDefect B ω (p.append q) = walkDefect B ω p + walkDefect B ω q := by
  simp only [walkDefect, Glue.walkCost_append, NNReal.coe_add]
  ring

theorem walkDefect_nonneg_of_edge_domination
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} {ω : Config}
    (hB : ∀ u v (huv : grid.Adj u v), B ω 0 v - B ω 0 u ≤ (ω ⟨s(u, v), huv⟩ : ℝ))
    {u v : ℤ × ℤ} (p : grid.Walk u v) : 0 ≤ walkDefect B ω p := by
  induction p with
  | nil => simp only [walkDefect, Shape.walkCost_nil, NNReal.coe_zero, sub_self, le_refl]
  | @cons u v w h p ih =>
    have hh := hB u v h
    simp only [walkDefect, Glue.walkCost_cons, NNReal.coe_add] at ih ⊢
    linarith only [hh, ih]

theorem walkDefect_le_of_isSubwalk
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} {ω : Config}
    (hB : ∀ u v (huv : grid.Adj u v), B ω 0 v - B ω 0 u ≤ (ω ⟨s(u, v), huv⟩ : ℝ))
    {u v x y : ℤ × ℤ} {p : grid.Walk u v} {q : grid.Walk x y} (hpq : p.IsSubwalk q) :
    walkDefect B ω p ≤ walkDefect B ω q := by
  obtain ⟨r, s, rfl⟩ := hpq
  rw [walkDefect_append, walkDefect_append]
  linarith only [walkDefect_nonneg_of_edge_domination hB r,
    walkDefect_nonneg_of_edge_domination hB s]

end AhlbergHoffman.Strict.Roads
