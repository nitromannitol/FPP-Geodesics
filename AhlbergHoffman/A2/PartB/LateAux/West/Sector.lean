/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.West.Angle
public import AhlbergHoffman.A2.PartB.LateAux.West.Frame
public import AhlbergHoffman.A2.PartB.LateAux.West.FarPoints
public import AhlbergHoffman.A2.Surface.EndsCCW
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Far points of a ray in an `A`-sector, and east as an accumulation direction

Everything is read in the frame `A`, through `toC (A x) = w * toC x`.
-/

@[expose] public section

open Filter Set Complex
open scoped Topology

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

/-- The lattice point as a complex number (as in `EndsCCW`). -/
def cc (z : ℤ × ℤ) : ℂ := ⟨(z.1 : ℝ), (z.2 : ℝ)⟩

theorem toC_toPlane (z : ℤ × ℤ) : toC (toPlane z) = cc z := by
  simp [toC, cc, toPlane]

theorem toC_smul (r : ℝ) (x : Plane) : toC (r • x) = (r : ℂ) * toC x := by
  apply Complex.ext <;> simp [toC]

theorem toC_sub (x y : Plane) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

theorem norm_toC (x : Plane) : ‖toC x‖ = ‖x‖ := by
  have h : ‖toC x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [toC]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem continuous_toC : Continuous toC := by
  have : toC = fun x : Plane => ((x 0 : ℝ) : ℂ) + ((x 1 : ℝ) : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [toC]
  rw [this]
  have h0 : Continuous fun x : Plane => x 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun x : Plane => x 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  fun_prop

/-- The complex multiplier of the rotation `A`. -/
noncomputable def rotW (A : Plane ≃ₗᵢ[ℝ] Plane) : ℂ := toC (A (EuclideanSpace.single 0 1))

theorem toC_rot (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1) (x : Plane) :
    toC (A x) = rotW A * toC x := by
  obtain ⟨h0, h1⟩ := rotation_coords A hdet x
  apply Complex.ext <;> simp [rotW, toC, h0, h1]; ring

theorem rotW_ne_zero (A : Plane ≃ₗᵢ[ℝ] Plane) : rotW A ≠ 0 := by
  intro h
  have := norm_toC (A (EuclideanSpace.single 0 1))
  rw [show toC (A (EuclideanSpace.single 0 1)) = rotW A from rfl, h] at this
  simp at this

/-- Large last visits have large index. -/
theorem exists_forall_lastVisit_ge (g : ℕ → ℤ × ℤ) (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k, IsLastVisit g n k → K ≤ k := by
  refine ⟨(Finset.range (K + 1)).sup fun j => (max |(g j).1| |(g j).2|).toNat, ?_⟩
  intro n hn k hk
  by_contra hlt
  push Not at hlt
  have h1 := hk.2 (k + 1) (Nat.lt_succ_self k)
  have h2 : (max |(g (k + 1)).1| |(g (k + 1)).2|).toNat ≤
      (Finset.range (K + 1)).sup fun j => (max |(g j).1| |(g j).2|).toNat :=
    Finset.le_sup (f := fun j => (max |(g j).1| |(g j).2|).toNat)
      (Finset.mem_range.mpr (by omega))
  have h3 := Int.self_le_toNat (max |(g (k + 1)).1| |(g (k + 1)).2|)
  omega

theorem isOpen_sector {α β : ℝ} : IsOpen {z : ℂ | z ∈ slitPlane ∧ α < z.arg ∧ z.arg < β} := by
  have hc : ContinuousOn Complex.arg slitPlane := fun z hz =>
    (Complex.continuousAt_arg hz).continuousWithinAt
  have := hc.isOpen_inter_preimage Complex.isOpen_slitPlane (isOpen_Ioo (a := α) (b := β))
  convert this using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo]

/-- Far points of a ray whose accumulation directions lie in an `A`-sector lie in that sector. -/
theorem eventually_arg_mem {g : ℕ → ℤ × ℤ} (hg : Function.Injective g)
    (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1) {α β : ℝ}
    (hsub : ∀ u ∈ dir g, toC (A u) ∈ slitPlane ∧ α < (toC (A u)).arg ∧ (toC (A u)).arg < β) :
    ∀ᶠ k in atTop, α < (rotW A * cc (g k)).arg ∧ (rotW A * cc (g k)).arg < β := by
  have hopen : IsOpen {x : Plane | toC (A x) ∈ {z : ℂ | z ∈ slitPlane ∧ α < z.arg ∧ z.arg < β}} :=
    isOpen_sector.preimage (continuous_toC.comp A.continuous)
  filter_upwards [eventually_unitDir_mem_of_dir_subset hg hopen (fun u hu => hsub u hu)] with k hk
  obtain ⟨hs, h1, h2⟩ := hk
  by_cases h0 : g k = 0
  · exfalso
    have : unitDir (g k) = 0 := by simp [unitDir, h0, toPlane]
    rw [this] at hs
    have h00 : toC (A 0) = 0 := by rw [map_zero]; apply Complex.ext <;> simp [toC]
    rw [h00] at hs
    simp [Complex.mem_slitPlane_iff] at hs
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
    rw [this, Complex.arg_real_mul _ hpos] at h1 h2
    exact ⟨h1, h2⟩

end AhlbergHoffman.A2.PartB.Late
