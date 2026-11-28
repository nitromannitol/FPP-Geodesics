/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.West.Sector

/-!
# East accumulation directions from the end order

If a west lattice ray `h` lies counterclockwise between `L` and `U`, then east (in the frame `A`) is an
accumulation direction of both `L` and `U`.
-/

@[expose] public section

open Filter Set Complex
open scoped Topology

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

theorem cc_zero : cc 0 = 0 := Complex.ext (by simp [cc]) (by simp [cc])

theorem two_pi_third_le_abs_arg {z : ℂ} (hz : z ≠ 0) (h : z.re + |z.im| ≤ 0) :
    2 * Real.pi / 3 ≤ |z.arg| := by
  by_contra hlt
  push Not at hlt
  have hp := Real.pi_pos
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg z.arg) (by linarith) hlt
  have h3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [Real.cos_abs, Complex.cos_arg hz, h3] at hcos
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre : z.re < 0 := by
    by_contra hge
    push Not at hge
    have : z.im = 0 := by
      have := abs_nonneg z.im
      have h0 : |z.im| ≤ 0 := by linarith
      exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
    apply hz
    apply Complex.ext
    · have h00 : |z.im| = 0 := by rw [this]; simp
      show z.re = 0
      linarith
    · simpa using this
  have hsq : ‖z‖ ^ 2 ≤ 4 * z.re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have : z.im ^ 2 ≤ z.re ^ 2 := by
      have h1 : |z.im| ≤ -z.re := by linarith
      nlinarith [sq_abs z.im, abs_nonneg z.im]
    nlinarith
  have : ‖z‖ ≤ -2 * z.re := by nlinarith
  rw [lt_div_iff₀ hn] at hcos
  linarith

/-- Distance of the normalized point to east in the frame `A` is at most its angle. -/
theorem norm_sub_east_le (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1)
    {z : ℤ × ℤ} (hz : rotW A * cc z ≠ 0) :
    ‖A (unitDir z) - EuclideanSpace.single 0 1‖ ≤ |(rotW A * cc z).arg| := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply hz
    rw [cc_zero, mul_zero]
  have hne : toPlane z ≠ 0 := by
    intro h
    apply hz0
    have a1 := congrArg (fun p : Plane => p 0) h
    have a2 := congrArg (fun p : Plane => p 1) h
    simp [toPlane] at a1 a2
    exact Prod.ext (by simpa using a1) (by simpa using a2)
  have hpos : 0 < ‖toPlane z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hne)
  have e1 : toC (A (unitDir z)) = ((‖toPlane z‖⁻¹ : ℝ) : ℂ) * (rotW A * cc z) := by
    rw [unitDir, map_smul, toC_smul, toC_rot A hdet, toC_toPlane]
  have hn1 : ‖toC (A (unitDir z))‖ = 1 := by
    rw [norm_toC, A.norm_map]; exact norm_unitDir_eq_one hz0
  have e2 : (toC (A (unitDir z))).arg = (rotW A * cc z).arg := by
    rw [e1, Complex.arg_real_mul _ hpos]
  have e3 : toC (A (unitDir z)) = Complex.exp (Complex.I * ((toC (A (unitDir z))).arg : ℝ)) := by
    have := Complex.norm_mul_exp_arg_mul_I (toC (A (unitDir z)))
    rw [hn1] at this
    rw [mul_comm]
    simpa using this.symm
  have e0 : toC (EuclideanSpace.single 0 1 : Plane) = 1 := by
    apply Complex.ext <;> simp [toC]
  rw [← norm_toC, toC_sub, e0, ← e2]
  conv_lhs => rw [e3]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (toC (A (unitDir z))).arg)
  simpa using this

/-- East in the frame `A` is an accumulation direction of `g` if the angles of its far points
come arbitrarily close to zero. -/
theorem mem_dir_of_arg_small (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1)
    {g : ℕ → ℤ × ℤ}
    (h : ∀ η : ℝ, 0 < η → ∀ K : ℕ, ∃ k ≥ K, |(rotW A * cc (g k)).arg| < η ∧
      rotW A * cc (g k) ≠ 0) :
    A.symm (EuclideanSpace.single 0 1) ∈ dir g := by
  have hz : ∀ k, rotW A * cc (g k) ≠ 0 → g k ≠ 0 := by
    intro k hk h0; apply hk; rw [h0, cc_zero, mul_zero]
  have hn : ‖A.symm (EuclideanSpace.single 0 1 : Plane)‖ = 1 := by
    rw [A.symm.norm_map]; simp
  refine ⟨hn, ?_⟩
  rw [mapClusterPt_iff_frequently]
  intro s hs
  have hs' : A.symm ⁻¹' s ∈ 𝓝 (EuclideanSpace.single 0 1 : Plane) :=
    A.symm.continuous.continuousAt.preimage_mem_nhds hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs'
  rw [Filter.frequently_atTop]
  intro K
  obtain ⟨k, hk, hlt, hne⟩ := h ε hε K
  refine ⟨k, hk, ?_⟩
  have := norm_sub_east_le A hdet hne
  have hm : A (unitDir (g k)) ∈ Metric.ball (EuclideanSpace.single 0 1 : Plane) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt this hlt
  simpa using hball hm

end AhlbergHoffman.A2.PartB.Late
