/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.NoOvertake.Refl
public import AhlbergHoffman.A2.PartB.LateAux.West.NoOvertake.Conv
public import AhlbergHoffman.Statements.Dir
/-!
# West cones, the angle from west, and accumulation directions
-/
@[expose] public section
open Filter Set Complex Real
open scoped Topology
namespace AhlbergHoffman.A2.PartB
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartB.Late

/-- The open cone of slope `τ` around the `A`-west direction. -/
def InWestCone (A : Plane ≃ₗᵢ[ℝ] Plane) (τ : ℝ) (x : Plane) : Prop :=
  |(A x) 1| < τ * -(A x) 0

/-- The angle of `u` from `A`-west, measured counterclockwise, in `(0, 2π]`; it equals `2π` exactly
on the west direction, and is continuous elsewhere. -/
noncomputable def angW (A : Plane ≃ₗᵢ[ℝ] Plane) (u : Plane) : ℝ :=
  Complex.arg (toC (A u)) + π

theorem isOpen_inWestCone (A : Plane ≃ₗᵢ[ℝ] Plane) (τ : ℝ) : IsOpen {x | InWestCone A τ x} := by
  have h0 : Continuous fun u : Plane => (A u) 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp A.continuous
  have h1 : Continuous fun u : Plane => (A u) 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp A.continuous
  exact isOpen_lt (by fun_prop) (by fun_prop)

theorem inWestCone_iff (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1) (τ : ℝ)
    (z : ℤ × ℤ) :
    InWestCone A τ (toPlane z) ↔ |(rotW A * cc z).im| < τ * -(rotW A * cc z).re := by
  obtain ⟨r, i⟩ := Z_re_im A hdet z
  rw [r, i]; rfl

theorem inWestCone_of_unitDir (A : Plane ≃ₗᵢ[ℝ] Plane) {τ : ℝ} {z : ℤ × ℤ}
    (h : InWestCone A τ (unitDir z)) : InWestCone A τ (toPlane z) := by
  have hz : toPlane z ≠ 0 := by
    intro h0
    have : unitDir z = 0 := by simp [unitDir, h0]
    rw [this] at h
    simp [InWestCone] at h
  have hpos : 0 < ‖toPlane z‖ := norm_pos_iff.mpr hz
  have e : toPlane z = ‖toPlane z‖ • unitDir z := by
    rw [unitDir, smul_inv_smul₀ hpos.ne']
  unfold InWestCone at h ⊢
  rw [e, map_smul]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hpos]
  nlinarith

/-- Accumulation directions of a path eventually outside an open cone are outside it. -/
theorem dir_not_cone (A : Plane ≃ₗᵢ[ℝ] Plane) {τ : ℝ} {g : ℕ → ℤ × ℤ}
    (hg : ∀ᶠ k in atTop, ¬ InWestCone A τ (toPlane (g k))) {u : Plane} (hu : u ∈ dir g) :
    ¬ InWestCone A τ u := by
  intro hmem
  have := (mapClusterPt_iff_frequently.1 hu.2) _ ((isOpen_inWestCone A τ).mem_nhds hmem)
  obtain ⟨k, hk1, hk2⟩ := (this.and_eventually hg).exists
  exact hk2 (inWestCone_of_unitDir A hk1)

theorem norm_rotW (A : Plane ≃ₗᵢ[ℝ] Plane) : ‖rotW A‖ = 1 := by
  have := norm_toC (A (EuclideanSpace.single 0 1))
  rw [show toC (A (EuclideanSpace.single 0 1)) = rotW A from rfl, A.norm_map] at this
  rw [this]
  simp

theorem toC_mem_slit {A : Plane ≃ₗᵢ[ℝ] Plane} {τ : ℝ} {u : Plane} (hu : ‖u‖ = 1)
    (hτ : 0 < τ) (h : ¬ InWestCone A τ u) : toC (A u) ∈ slitPlane := by
  by_contra hs
  rw [Complex.mem_slitPlane_iff] at hs
  push Not at hs
  obtain ⟨h1, h2⟩ := hs
  have hn : ‖toC (A u)‖ = 1 := by rw [norm_toC, A.norm_map, hu]
  have him : (A u) 1 = 0 := by simpa [toC] using h2
  have hre : (A u) 0 < 0 := by
    rcases h1.lt_or_eq with h3 | h3
    · simpa [toC] using h3
    · exfalso
      have : toC (A u) = 0 := Complex.ext (by simpa [toC] using h3) (by simpa [toC] using h2)
      rw [this] at hn; simp at hn
  apply h
  unfold InWestCone
  rw [him]
  simp only [abs_zero]
  nlinarith

/-- A direction accumulated by a path leaves infinitely many far points near it. -/
theorem frequently_arg_near (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1)
    {g : ℕ → ℤ × ℤ} {u : Plane} (hu : u ∈ dir g) (hs : toC (A u) ∈ slitPlane) {α β : ℝ}
    (h1 : α < (toC (A u)).arg) (h2 : (toC (A u)).arg < β) :
    ∃ᶠ k in atTop, α < (rotW A * cc (g k)).arg ∧ (rotW A * cc (g k)).arg < β := by
  have hopen : IsOpen {x : Plane | toC (A x) ∈ {z : ℂ | z ∈ slitPlane ∧ α < z.arg ∧ z.arg < β}} :=
    isOpen_sector.preimage (continuous_toC.comp A.continuous)
  have hmem : u ∈ {x : Plane | toC (A x) ∈ {z : ℂ | z ∈ slitPlane ∧ α < z.arg ∧ z.arg < β}} :=
    ⟨hs, h1, h2⟩
  have := (mapClusterPt_iff_frequently.1 hu.2) _ (hopen.mem_nhds hmem)
  refine this.mono fun k hk => ?_
  obtain ⟨hs', h1', h2'⟩ := hk
  by_cases h0 : g k = 0
  · exfalso
    have : unitDir (g k) = 0 := by simp [unitDir, h0, toPlane]
    rw [this] at hs'
    have h00 : toC (A 0) = 0 := by rw [map_zero]; apply Complex.ext <;> simp [toC]
    rw [h00] at hs'
    simp [Complex.mem_slitPlane_iff] at hs'
  · have hne : toPlane (g k) ≠ 0 := by
      intro h
      apply h0
      have a1 := congrArg (fun p : Plane => p 0) h
      have a2 := congrArg (fun p : Plane => p 1) h
      simp [toPlane] at a1 a2
      exact Prod.ext (by simpa using a1) (by simpa using a2)
    have hpos : 0 < ‖toPlane (g k)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hne)
    have : toC (A (unitDir (g k))) = ((‖toPlane (g k)‖⁻¹ : ℝ) : ℂ) * (rotW A * cc (g k)) := by
      rw [unitDir, map_smul, toC_smul, toC_rot A hdet, toC_toPlane]
    rw [this, Complex.arg_real_mul _ hpos] at h1' h2'
    exact ⟨h1', h2'⟩

theorem arg_toC_mem_Ioc (A : Plane ≃ₗᵢ[ℝ] Plane) (u : Plane) :
    -π < (toC (A u)).arg ∧ (toC (A u)).arg ≤ π :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

theorem angW_pos (A : Plane ≃ₗᵢ[ℝ] Plane) (u : Plane) : 0 < angW A u := by
  unfold angW; linarith [(arg_toC_mem_Ioc A u).1]

theorem angW_le (A : Plane ≃ₗᵢ[ℝ] Plane) (u : Plane) : angW A u ≤ 2 * π := by
  unfold angW; linarith [(arg_toC_mem_Ioc A u).2]

/-- Strict cone and the frame angle of a lattice point. -/
theorem abs_psi_gt_of_inWestCone (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1)
    {τ : ℝ} (hτ : 0 < τ) {z : ℤ × ℤ} (h : InWestCone A τ (toPlane z)) :
    π - Real.arctan τ < |psi (rotW A) z| := by
  rw [inWestCone_iff A hdet] at h
  have hre : (rotW A * cc z).re < 0 := by
    by_contra hneg
    push Not at hneg
    have := abs_nonneg (rotW A * cc z).im
    nlinarith [h, mul_nonneg hτ.le hneg]
  exact abs_arg_gt_of_cone hre h

theorem abs_psi_le_of_not_inWestCone (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hdet : LinearMap.det A.toLinearMap = 1) {τ : ℝ} (hτ : 0 < τ) {z : ℤ × ℤ}
    (h : ¬ InWestCone A τ (toPlane z)) : |psi (rotW A) z| ≤ π - Real.arctan τ := by
  by_contra hlt
  push Not at hlt
  apply h
  rw [inWestCone_iff A hdet]
  obtain ⟨h1, h2⟩ := cone_of_abs_arg_gt hτ hlt
  exact h2

end AhlbergHoffman.A2.PartB
