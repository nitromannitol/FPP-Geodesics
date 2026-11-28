/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Bookkeeping for `sum_slopeClass_faceSup_le`

Deterministic `ENNReal` bookkeeping behind the perimeter bound summed over the classes
(Part II, (5.5) and Section 5.2): the exchange of the finite sums over the faces and the
steps with the sum over the classes, and the factorization of the class sum of the products
`c (V + W)` once the class sums of `V` and `W` are bounded.
-/

public section

open Set

namespace AhlbergHoffman.A2.EndBoundary

/-- A countable sum of list sums is the list sum of the countable sums. -/
theorem classSumBound_tsum_list_sum {α : Type*} (L : List α) (f : ℕ → α → ENNReal) :
    ∑' i, (L.map (f i)).sum = (L.map fun p => ∑' i, f i p).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ENNReal.tsum_add, ih]

/-- The finite sums over the faces commute with the sum over the classes (counted at their first member). -/
theorem classSumBound_swap (s : Set ℕ) (G : ℕ → ℕ → ℕ → ENNReal) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑' i, s.indicator (fun i => G i j k) i =
      ∑' i, s.indicator (fun i => ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, G i j k) i := by
  classical
  have h : ∀ i, s.indicator (fun i => ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, G i j k) i =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, s.indicator (fun i => G i j k) i := by
    intro i
    by_cases hi : i ∈ s <;> simp [hi]
  simp only [h]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]

/-- If every class is bounded by the steps of a perimeter list with weights `c` and the class sums of the two
variations are bounded step by step, then the sum over the classes of the face sums is bounded by the perimeter
sum with the class sums replaced by the bounds. -/
theorem classSumBound_combine {α : Type*} (s : Set ℕ) (G : ℕ → ℕ → ℕ → ENNReal) (N : ℕ) (L : List α)
    (c : α → ENNReal) (V W : ℕ → α → ENNReal) (A B : α → ENNReal)
    (hG : ∀ i ∈ s, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, G i j k ≤
      (L.map fun p => c p * (V i p + W i p)).sum)
    (hV : ∀ p ∈ L, ∑' i, s.indicator (fun i => V i p) i ≤ A p)
    (hW : ∀ p ∈ L, ∑' i, s.indicator (fun i => W i p) i ≤ B p) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑' i, s.indicator (fun i => G i j k) i ≤
      (L.map fun p => c p * (A p + B p)).sum := by
  classical
  rw [classSumBound_swap]
  calc ∑' i, s.indicator (fun i => ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, G i j k) i
      ≤ ∑' i, (L.map fun p => c p * (s.indicator (fun i => V i p) i +
          s.indicator (fun i => W i p) i)).sum := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        by_cases hi : i ∈ s
        · simpa [hi] using hG i hi
        · simp [hi]
    _ = (L.map fun p => c p * (∑' i, s.indicator (fun i => V i p) i +
          ∑' i, s.indicator (fun i => W i p) i)).sum := by
        rw [classSumBound_tsum_list_sum L (fun i p => c p * (s.indicator (fun i => V i p) i +
          s.indicator (fun i => W i p) i))]
        refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
    _ ≤ (L.map fun p => c p * (A p + B p)).sum :=
        List.sum_le_sum fun p hp => by
          gcongr
          · exact hV p hp
          · exact hW p hp

end AhlbergHoffman.A2.EndBoundary
