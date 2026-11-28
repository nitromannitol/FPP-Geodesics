/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Confine.StairDirection
public import AhlbergHoffman.A2.PartB.LateAux.Curve.ApproximationDir
public import AhlbergHoffman.A2.PartC.WedgeAux.Cone

/-! # Digital paths: monotone lattice paths following a real slope function -/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman
open Set Filter
open scoped Topology

/-- The lattice path from `z` that after `n` steps has taken `⌊g n⌋` steps of `(0, σy)` and the
remaining steps of `(σx, 0)`. -/
noncomputable def digitalPath (z : ℤ × ℤ) (σx σy : ℤ) (g : ℕ → ℝ) (n : ℕ) : ℤ × ℤ :=
  (z.1 + ((n : ℤ) - (⌊g n⌋₊ : ℤ)) * σx, z.2 + (⌊g n⌋₊ : ℤ) * σy)

/-- A slope function: it starts at `0` and increases by at most `1` and at least `0` each step. -/
structure DigitalSlope (g : ℕ → ℝ) : Prop where
  zero : g 0 = 0
  mono : ∀ n, g n ≤ g (n + 1)
  step : ∀ n, g (n + 1) ≤ g n + 1

theorem DigitalSlope.nonneg {g : ℕ → ℝ} (h : DigitalSlope g) (n : ℕ) : 0 ≤ g n := by
  induction n with
  | zero => rw [h.zero]
  | succ n ih => exact ih.trans (h.mono n)

theorem DigitalSlope.le_self {g : ℕ → ℝ} (h : DigitalSlope g) (n : ℕ) : g n ≤ n := by
  induction n with
  | zero => rw [h.zero]; simp
  | succ n ih => have := h.step n; push_cast; linarith

theorem DigitalSlope.floor_step {g : ℕ → ℝ} (h : DigitalSlope g) (n : ℕ) :
    ⌊g (n + 1)⌋₊ = ⌊g n⌋₊ ∨ ⌊g (n + 1)⌋₊ = ⌊g n⌋₊ + 1 := by
  have h1 : ⌊g n⌋₊ ≤ ⌊g (n + 1)⌋₊ := Nat.floor_le_floor (h.mono n)
  have h2 : ⌊g (n + 1)⌋₊ ≤ ⌊g n + 1⌋₊ := Nat.floor_le_floor (h.step n)
  rw [Nat.floor_add_one (h.nonneg n)] at h2
  omega

theorem DigitalSlope.floor_le {g : ℕ → ℝ} (h : DigitalSlope g) (n : ℕ) : ⌊g n⌋₊ ≤ n :=
  Nat.floor_le_of_le (h.le_self n)

theorem digitalPath_zero (z : ℤ × ℤ) (σx σy : ℤ) {g : ℕ → ℝ} (h : DigitalSlope g) :
    digitalPath z σx σy g 0 = z := by
  simp [digitalPath, h.zero]

theorem digitalPath_adj {z : ℤ × ℤ} {σx σy : ℤ} (hx : σx = 1 ∨ σx = -1) (hy : σy = 1 ∨ σy = -1)
    {g : ℕ → ℝ} (h : DigitalSlope g) (n : ℕ) :
    Planar.squareLattice.Adj (digitalPath z σx σy g n) (digitalPath z σx σy g (n + 1)) := by
  rw [Planar.squareLattice_adj]
  rcases h.floor_step n with e | e <;> simp only [digitalPath, e] <;> push_cast <;>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

theorem digitalPath_injective {z : ℤ × ℤ} {σx σy : ℤ} (hx : σx = 1 ∨ σx = -1)
    (hy : σy = 1 ∨ σy = -1) (g : ℕ → ℝ) : Function.Injective (digitalPath z σx σy g) := by
  intro a b hab
  simp only [digitalPath, Prod.mk.injEq] at hab
  obtain ⟨h1, h2⟩ := hab
  have hx0 : σx ≠ 0 := by rcases hx with rfl | rfl <;> simp
  have hy0 : σy ≠ 0 := by rcases hy with rfl | rfl <;> simp
  have e1 := mul_right_cancel₀ hx0 (add_left_cancel h1)
  have e2 := mul_right_cancel₀ hy0 (add_left_cancel h2)
  omega

theorem isRay_digitalPath {z : ℤ × ℤ} {σx σy : ℤ} (hx : σx = 1 ∨ σx = -1)
    (hy : σy = 1 ∨ σy = -1) {g : ℕ → ℝ} (h : DigitalSlope g) :
    Planar.IsRay Planar.squareLattice (digitalPath z σx σy g) :=
  ⟨digitalPath_adj hx hy h, digitalPath_injective hx hy g⟩

/-- The `i`-th frame coordinate of the image of the first lattice basis vector. -/
noncomputable abbrev frameX (A : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 2) : ℝ := (A (toPlane (1, 0))) i

/-- The `i`-th frame coordinate of the image of the second lattice basis vector. -/
noncomputable abbrev frameY (A : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 2) : ℝ := (A (toPlane (0, 1))) i

/-- The frame coordinates of a digital path: the exact linear part plus a bounded remainder. -/
theorem frame_digitalPath (A : Plane ≃ₗᵢ[ℝ] Plane) (z : ℤ × ℤ) (σx σy : ℤ) (g : ℕ → ℝ) (n : ℕ)
    (i : Fin 2) :
    (A (toPlane (digitalPath z σx σy g n))) i =
      (A (toPlane z)) i + ((n : ℝ) - g n) * (σx * frameX A i) + g n * (σy * frameY A i) +
        (g n - ⌊g n⌋₊) * ((σx * frameX A i) - σy * frameY A i) := by
  rw [frame_apply_toPlane A _ i, frame_apply_toPlane A z i]
  simp only [digitalPath, frameX, frameY]
  push_cast
  ring

theorem frame_columns' (A : Plane ≃ₗᵢ[ℝ] Plane) :
    frameX A 0 ^ 2 + frameX A 1 ^ 2 = 1 ∧ frameY A 0 ^ 2 + frameY A 1 ^ 2 = 1 ∧
      frameX A 0 * frameY A 0 + frameX A 1 * frameY A 1 = 0 := by
  have n1 : ‖A (toPlane (1, 0))‖ = 1 := by
    rw [A.norm_map]; exact norm_toPlane_of_unitStep (Or.inl rfl)
  have n2 : ‖A (toPlane (0, 1))‖ = 1 := by
    rw [A.norm_map]; exact norm_toPlane_of_unitStep (Or.inr (Or.inr (Or.inl rfl)))
  have i12 : inner ℝ (A (toPlane (1, 0))) (A (toPlane (0, 1))) = 0 := by
    rw [A.inner_map_map]
    simp [toPlane, PiLp.inner_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · have := n1
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at this
    simpa [sq_abs, frameX] using this
  · have := n2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at this
    simpa [sq_abs, frameY] using this
  · simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at i12
    simp only [frameX, frameY]
    linarith

/-- The remainder vector `σx X - σy Y` of a digital path has coordinates of size at most `3/2`. -/
theorem abs_frame_remainder_le (A : Plane ≃ₗᵢ[ℝ] Plane) {σx σy : ℤ} (hx : σx = 1 ∨ σx = -1)
    (hy : σy = 1 ∨ σy = -1) (i : Fin 2) :
    |(σx : ℝ) * frameX A i - σy * frameY A i| ≤ 3 / 2 := by
  obtain ⟨c1, c2, c3⟩ := frame_columns' A
  have hx2 : (σx : ℝ) ^ 2 = 1 := by rcases hx with rfl | rfl <;> norm_num
  have hy2 : (σy : ℝ) ^ 2 = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hsum : ((σx : ℝ) * frameX A 0 - σy * frameY A 0) ^ 2 +
      ((σx : ℝ) * frameX A 1 - σy * frameY A 1) ^ 2 = 2 := by
    linear_combination (σx : ℝ) ^ 2 * c1 + (σy : ℝ) ^ 2 * c2 - 2 * σx * σy * c3 + hx2 + hy2
  have h0 := sq_nonneg ((σx : ℝ) * frameX A 0 - σy * frameY A 0)
  have h1 := sq_nonneg ((σx : ℝ) * frameX A 1 - σy * frameY A 1)
  fin_cases i
  · simp only [Fin.zero_eta]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · simp only [Fin.mk_one]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- The norm of a plane vector is at most the sum of its absolute coordinates. -/
theorem norm_le_abs_add (x : Plane) : ‖x‖ ≤ |x 0| + |x 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1)]

/-- A lattice ray within bounded distance of nonnegative multiples of a fixed vector has exactly
the direction of that vector. -/
theorem dir_eq_of_approx {S : ℕ → ℤ × ℤ} (hS : Planar.IsRay Planar.squareLattice S) {w : Plane}
    (hw : w ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hclose : ∀ n, ∃ t : ℝ, 0 ≤ t ∧ ‖toPlane (S n) - t • w‖ ≤ C) :
    dir S = {‖w‖⁻¹ • w} := by
  have ht := tendsto_unitDir_of_halfLine_approximation (PartC.ray_norm_tendsto_atTop hS) hC hclose
  ext u
  constructor
  · intro hu
    obtain ⟨φ, hφ, hφt⟩ := hu.2.tendsto_subseq
    have he : u = ‖w‖⁻¹ • w :=
      tendsto_nhds_unique hφt (ht.comp hφ.tendsto_atTop)
    exact mem_singleton_iff.mpr he
  · intro hu
    rw [mem_singleton_iff] at hu
    subst u
    refine ⟨?_, ht.mapClusterPt⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

end AhlbergHoffman.A2.PartB.Late
