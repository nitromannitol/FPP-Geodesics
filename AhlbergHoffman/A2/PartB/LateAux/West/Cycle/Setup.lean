/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.South
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Line
public import AhlbergHoffman.A2.PartB.LateAux.Confine.StairCone
public import AhlbergHoffman.A2.PartB.LateAux.Confine.StairDirection
/-!
# Frame data for the west-ray configuration

Reading the rotation `A` as multiplication by `rotW A`: coordinates, an axis direction in the south cone,
points of a ray in the south cone, and a west staircase.
-/
@[expose] public section
open Filter Set Complex
open scoped Topology
namespace AhlbergHoffman.A2.PartB.Late
open AhlbergHoffman AhlbergHoffman.A2

theorem Z_re_im (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1) (z : ℤ × ℤ) :
    (rotW A * cc z).re = (A (toPlane z)) 0 ∧ (rotW A * cc z).im = (A (toPlane z)) 1 := by
  have e := toC_rot A hdet (toPlane z)
  rw [toC_toPlane] at e
  rw [← e]
  exact ⟨rfl, rfl⟩

/-- Some lattice axis direction lies in the closed south cone of the frame. -/
theorem exists_axis_south (A : Plane ≃ₗᵢ[ℝ] Plane) :
    ∃ e : ℤ × ℤ, IsUnitStep e ∧ (rotW A * cc e).im ≤ -|(rotW A * cc e).re| := by
  set a := (rotW A).re with ha
  set c := (rotW A).im with hc
  have hcc : ∀ x y : ℤ, (rotW A * cc (x, y)).re = a * x - c * y ∧
      (rotW A * cc (x, y)).im = a * y + c * x := by
    intro x y
    simp [cc, Complex.mul_re, Complex.mul_im, ha, hc]
  by_cases h1 : |c| ≤ |a|
  · by_cases h2 : 0 ≤ a
    · refine ⟨(0, -1), Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      obtain ⟨r, i⟩ := hcc 0 (-1)
      rw [r, i]
      norm_num
      linarith [abs_of_nonneg h2]
    · refine ⟨(0, 1), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      obtain ⟨r, i⟩ := hcc 0 1
      rw [r, i]
      norm_num
      linarith [abs_of_neg (not_le.mp h2)]
  · by_cases h2 : 0 ≤ c
    · refine ⟨(-1, 0), Or.inr (Or.inl rfl), ?_⟩
      obtain ⟨r, i⟩ := hcc (-1) 0
      rw [r, i]
      norm_num
      linarith [abs_of_nonneg h2, not_le.mp h1]
    · refine ⟨(1, 0), Or.inl rfl, ?_⟩
      obtain ⟨r, i⟩ := hcc 1 0
      rw [r, i]
      norm_num
      linarith [abs_of_neg (not_le.mp h2), not_le.mp h1]

/-- The normalized point of a lattice point in the open south cone lies in the closed south cone. -/
theorem cone_of_unitDir (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1)
    {z : ℤ × ℤ} (h : (A (unitDir z)) 1 < -|(A (unitDir z)) 0|) :
    (rotW A * cc z).im ≤ -|(rotW A * cc z).re| := by
  obtain ⟨r, i⟩ := Z_re_im A hdet z
  rw [r, i]
  have e : A (unitDir z) = ‖toPlane z‖⁻¹ • A (toPlane z) := by rw [unitDir, map_smul]
  rw [e] at h
  simp only [PiLp.smul_apply, smul_eq_mul] at h
  have hc : 0 ≤ ‖toPlane z‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  rw [abs_mul, abs_of_nonneg hc] at h
  rcases hc.eq_or_lt with h0 | h0
  · rw [← h0] at h; simp at h
  · have : ‖toPlane z‖⁻¹ * (A (toPlane z)) 1 < ‖toPlane z‖⁻¹ * (-|(A (toPlane z)) 0|) := by
      linarith
    exact (lt_of_mul_lt_mul_left this hc).le

/-- A direction in the open south cone gives infinitely many points of the ray in the south cone. -/
theorem frequently_south_cone (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1)
    {g : ℕ → ℤ × ℤ} (h : A.symm !₂[0, -1] ∈ dir g) :
    ∃ᶠ k in atTop, (rotW A * cc (g k)).im ≤ -|(rotW A * cc (g k)).re| := by
  have hopen : IsOpen {u : Plane | (A u) 1 < -|(A u) 0|} := by
    have h0 : Continuous fun u : Plane => (A u) 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp A.continuous
    have h1 : Continuous fun u : Plane => (A u) 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp A.continuous
    exact isOpen_lt h1 (by fun_prop)
  have hmem : A.symm !₂[0, -1] ∈ {u : Plane | (A u) 1 < -|(A u) 0|} := by
    simp
  have := (mapClusterPt_iff_frequently.1 h.2) _ (hopen.mem_nhds hmem)
  exact this.mono fun k hk => cone_of_unitDir A hdet hk

/-- A west staircase of lattice points in the open west cone of the frame. -/
theorem exists_west_stair (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1) :
    ∃ u₀ u₁ : ℤ × ℤ, IsUnitStep u₀ ∧ IsUnitStep u₁ ∧ 0 ≤ u₀.1 * u₁.1 + u₀.2 * u₁.2 ∧
      ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
        (rotW A * cc (stairRay 0 u₀ u₁ k)).re + |(rotW A * cc (stairRay 0 u₀ u₁ k)).im| < 0 := by
  obtain ⟨u₀, u₁, h0, h1, hdot, hd⟩ := exists_stair_direction A
  obtain ⟨B, κ, hκ, hB⟩ := stair_west_bound A hd 0
  refine ⟨u₀, u₁, h0, h1, hdot, ⌈B / κ⌉₊ + 1, fun k hk => ?_⟩
  obtain ⟨r, i⟩ := Z_re_im A hdet (stairRay 0 u₀ u₁ k)
  rw [r, i]
  have h2 : B / κ < k := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hk)
  rw [div_lt_iff₀ hκ] at h2
  have := hB k
  linarith

end AhlbergHoffman.A2.PartB.Late
