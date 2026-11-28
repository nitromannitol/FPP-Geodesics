/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.R418.Basic.Plane
public import AhlbergHoffman.R418.Basic.Geodesic

/-! # Passage-time estimates used to exclude zero velocity -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Velocity

/-- The prescribed successor at the root of a following line is a lattice neighbor. -/
theorem successor_adj {ω : Config} {ℓ : ℤ → ℤ × ℤ} {x : ℤ × ℤ}
    {s : ℤ × ℤ → ℤ × ℤ} (hℓ : IsBigeodesic ω ℓ) (h0 : ℓ 0 = x)
    (hfollow : ∀ i : ℤ, ℓ (i + 1) = ℓ i + s (ℓ i)) : grid.Adj x (x + s x) := by
  have h1 : ℓ 1 = x + s x := by simpa only [zero_add, h0] using hfollow 0
  simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_add, h0, h1] using
    (hℓ 0).choose 0

/-- Positive weights and existence of a minimizing walk imply positive distance between
distinct vertices. -/
theorem passageTime_pos {ω : Config} (hω : IsMetricConfig ω) {u v : ℤ × ℤ} (hne : u ≠ v) :
    0 < (passageTime ω u v : ℝ) := by
  obtain ⟨p, hp, -⟩ := hω.2.2 u v
  rw [← hp]
  cases p with
  | nil => exact (hne rfl).elim
  | cons h q =>
    rw [Glue.walkCost_cons, NNReal.coe_add]
    exact add_pos_of_pos_of_nonneg (NNReal.coe_pos.2 (hω.1 _)) (NNReal.coe_nonneg _)

/-- Each coordinate of a unit lattice step has absolute value at most one. -/
theorem abs_coord_le_one {z : ℤ × ℤ} (hz : grid.Adj 0 z) (i : Fin 2) :
    |toPlane z i| ≤ 1 := by
  have ha : Planar.squareLattice.Adj 0 z := by
    simpa only [Planar.squareLattice_eq_fromRel, grid] using hz
  rw [Planar.squareLattice_adj_iff] at ha
  rcases ha with h | h | h | h <;> fin_cases i <;> simp_all [toPlane]

/-- A shape estimate turns zero spatial speed into zero passage-time speed. It is used
pathwise and requires no lower bound on the rate of escape. -/
theorem tendsto_passageTime_div_zero {ω : Config} {μ : PlaneNorm}
    (hshape : Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    {X : ℕ → ℤ × ℤ}
    (hX : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (X n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (passageTime ω 0 (X n) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hb⟩ := R418.exists_bound_of_tendsto hshape (ε := 1) zero_lt_one
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hμ := ((Convex.continuous_seminorm μ.1).tendsto 0).comp hX
  have hn := hX.norm
  simp only [map_zero] at hμ
  simp only [norm_zero] at hn
  have hlim := (hn.add hμ).add (hinv.mul_const K)
  simp only [zero_mul, add_zero] at hlim
  apply squeeze_zero (fun n => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (NNReal.coe_nonneg _)) (fun n => ?_) hlim
  have hbound : (passageTime ω 0 (X n) : ℝ) ≤ ‖toPlane (X n)‖ + μ.1 (toPlane (X n)) + K := by
    have hh := (le_abs_self ((passageTime ω 0 (X n) : ℝ) - μ.1 (toPlane (X n)))).trans (hb (X n))
    linarith only [hh]
  have hi : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  simpa only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hi, map_smul_eq_mul,
    mul_add] using mul_le_mul_of_nonneg_left hbound hi

/-- Passage times telescope along the forward arm of a line. -/
theorem passageTime_eq_sum {ω : Config} {ℓ : ℤ → ℤ × ℤ}
    (hℓ : IsBigeodesic ω ℓ) (h0 : ℓ 0 = 0) (n : ℕ) :
    (passageTime ω 0 (ℓ n) : ℝ) =
      ∑ j ∈ Finset.range n, (passageTime ω (ℓ j) (ℓ ((j : ℤ) + 1)) : ℝ) := by
  have hr : (fun j : ℕ => ℓ j) ∈ rays ω 0 := by
    refine ⟨h0, ?_⟩
    simpa only [zero_add] using hℓ 0
  induction n with
  | zero => simp only [Nat.cast_zero, h0, Shape.passageTime_self, NNReal.coe_zero,
      Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    have hh := R418.passageTime_ray_add hr (i := 0) (j := n) (k := n + 1)
      (Nat.zero_le n) (Nat.le_succ n)
    simpa only [Nat.cast_zero, h0, Nat.cast_add, Nat.cast_one, ih,
      Finset.sum_range_succ] using hh

end AhlbergHoffman.A2.PartC.Velocity
