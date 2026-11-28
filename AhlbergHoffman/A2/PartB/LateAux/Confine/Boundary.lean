/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Curve.Param
import Mathlib.Order.Interval.Set.Nat

/-! # Bounds for the exceptional vertices of a boundary ray -/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman
open Set

private theorem toPlane_sub_confinement (a b : ℤ × ℤ) :
    toPlane (a - b) = toPlane a - toPlane b := by
  ext k
  fin_cases k <;> simp [toPlane]

private theorem ray_distance_le_steps {ω : Config} {r : ℕ → ℤ × ℤ} {v : ℤ × ℤ}
    (hr : r ∈ rays ω v) (j n : ℕ) :
    dist (toPlane (r j - v)) (toPlane (r (j + n) - v)) ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hadj : grid.Adj (r (j + n)) (r (j + n + 1)) := hr.2.1 (j + n)
      have hstep := norm_toPlane_sub_of_grid_adj hadj
      have hdistStep : dist (toPlane (r (j + n) - v))
          (toPlane (r (j + n + 1) - v)) ≤ 1 := by
        rw [dist_eq_norm]
        have hdiff : toPlane (r (j + n) - v) - toPlane (r (j + n + 1) - v) =
            toPlane (r (j + n)) - toPlane (r (j + n + 1)) := by
          rw [toPlane_sub_confinement, toPlane_sub_confinement]
          abel
        rw [hdiff, norm_sub_rev]
        exact hstep.le
      calc
        dist (toPlane (r j - v)) (toPlane (r (j + (n + 1)) - v)) ≤
            dist (toPlane (r j - v)) (toPlane (r (j + n) - v)) +
              dist (toPlane (r (j + n) - v)) (toPlane (r (j + n + 1) - v)) := by
                rw [show j + (n + 1) = j + n + 1 by omega]
                exact dist_triangle _ _ _
        _ ≤ (n : ℝ) + 1 := add_le_add ih hdistStep
        _ = ((n + 1 : ℕ) : ℝ) := by norm_cast

/-- A ray with at most `m` vertices outside the cone stays within distance `m`
of the cone at every vertex. -/
theorem ray_vertex_near_cone_of_ncard_bad
    {ω : Config} {r : ℕ → ℤ × ℤ} {v : ℤ × ℤ}
    (hr : r ∈ rays ω v) (A : Plane ≃ₗᵢ[ℝ] Plane) {c : ℝ} {m : ℕ}
    (hcut : Set.ncard {i : ℕ | (A (toPlane (r i - v))) 0 <
      c * |(A (toPlane (r i - v))) 1|} ≤ m)
    (hfin : ({i : ℕ | (A (toPlane (r i - v))) 0 <
      c * |(A (toPlane (r i - v))) 1|}).Finite) :
    ∀ i, ∃ j ≤ i,
      c * |(A (toPlane (r j - v))) 1| ≤ (A (toPlane (r j - v))) 0 ∧
      dist (toPlane (r i - v)) (toPlane (r j - v)) ≤ (m : ℝ) := by
  intro i
  let bad : Set ℕ := {k | (A (toPlane (r k - v))) 0 <
    c * |(A (toPlane (r k - v))) 1|}
  have hroot : 0 ∉ bad := by
    have hzero : toPlane (r 0 - v) = 0 := by rw [hr.1]; simp [toPlane]
    simp only [bad, mem_ofPred_eq, hzero, map_zero, PiLp.zero_apply, abs_zero, mul_zero]
    norm_num
  by_cases hi : i ∉ bad
  · refine ⟨i, le_rfl, ?_, ?_⟩
    · exact le_of_not_gt hi
    · simp
  · let S : Finset ℕ := (Finset.range (i + 1)).filter fun k => k ∉ bad
    have hS : S.Nonempty := by
      refine ⟨0, ?_⟩
      simp [S, hroot]
    let j : ℕ := S.max' hS
    have hjS : j ∈ S := Finset.max'_mem S hS
    have hji : j ≤ i := by
      have := (Finset.mem_filter.mp hjS).1
      simp only [Finset.mem_range] at this
      omega
    have hjgood : j ∉ bad := (Finset.mem_filter.mp hjS).2
    have hbad_after : Set.Ioc j i ⊆ bad := by
      intro k hk
      simp only [Set.mem_Ioc] at hk
      by_contra hkbad
      have hkS : k ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hkbad⟩
      have hkj : k ≤ j := Finset.le_max' S k hkS
      exact (not_le_of_gt hk.1) hkj
    have hcard := Set.ncard_le_ncard hbad_after hfin
    rw [Set.ncard_Ioc_nat] at hcard
    have hgap : i - j ≤ m := hcard.trans hcut
    have hdist : dist (toPlane (r j - v)) (toPlane (r i - v)) ≤
        (i : ℝ) - (j : ℝ) := by
      have hidx : j + (i - j) = i := Nat.add_sub_of_le hji
      calc
        dist (toPlane (r j - v)) (toPlane (r i - v)) =
            dist (toPlane (r j - v)) (toPlane (r (j + (i - j)) - v)) := by rw [hidx]
        _ ≤ ((i - j : ℕ) : ℝ) := ray_distance_le_steps hr j (i - j)
        _ = (i : ℝ) - (j : ℝ) := by rw [Nat.cast_sub hji]
    refine ⟨j, hji, ?_, ?_⟩
    · simpa only [bad, mem_ofPred_eq] using le_of_not_gt hjgood
    · have hgapReal : (i : ℝ) - (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgap
      rw [dist_comm]
      exact hdist.trans hgapReal

end AhlbergHoffman.A2.PartB.Late
