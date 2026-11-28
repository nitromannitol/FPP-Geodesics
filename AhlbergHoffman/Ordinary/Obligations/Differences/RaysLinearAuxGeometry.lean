/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.Infra.Shape.Unique

/-!
# All simple rays are Busemann-linear: geometry of lattice points and supporting forms

Source: Part I, Section 7.

Elementary facts used for (7.6) and the final deduction:

* `dir_nonempty`: an escaping path has an accumulation direction;
* `eq_of_tendsto_lattice`: two linear forms whose difference is `o(|y|)` along the lattice agree
  (testing the two coordinate axes);
* `isSupporting_fderiv`, `fderiv_apply_self`: at a point of differentiability the derivative is a
  supporting form which is exact at that point.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.RaysLinearAux

/-- Lattice points as plane points commute with subtraction. -/
theorem toPlane_sub (x y : ℤ × ℤ) : toPlane (x - y) = toPlane x - toPlane y := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- The normalized point of a nonzero lattice point is a unit vector. -/
theorem norm_unitDir_eq_one {z : ℤ × ℤ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  have h := norm_ne_zero_iff.2 (Shape.toPlane_ne_zero hz)
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- An escaping path has an accumulation direction. -/
theorem dir_nonempty {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) : (dir g).Nonempty := by
  have hev : ∀ᶠ k in atTop, unitDir (g k) ∈ Metric.sphere (0 : Plane) 1 := by
    filter_upwards [hg.eventually (Filter.eventually_cofinite_ne 0)] with k hk
    rw [mem_sphere_zero_iff_norm]
    exact norm_unitDir_eq_one hk
  obtain ⟨u, hu, hc⟩ := (isCompact_sphere (0 : Plane) 1).exists_mapClusterPt (f := atTop)
    (u := fun k => unitDir (g k)) (tendsto_principal.2 hev)
  exact ⟨u, mem_sphere_zero_iff_norm.1 hu, hc⟩

/-- A linear form which is `o(|y|)` along the lattice vanishes: test the two coordinate axes. -/
theorem eq_of_tendsto_lattice (f h : Plane →L[ℝ] ℝ)
    (H : Tendsto (fun y : ℤ × ℤ => |f (toPlane y) - h (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0)) :
    f = h := by
  set ℓ : Plane →L[ℝ] ℝ := f - h with hℓ
  have hℓy : ∀ y : ℤ × ℤ, f (toPlane y) - h (toPlane y) = ℓ (toPlane y) := fun y => rfl
  simp only [hℓy] at H
  -- along the two coordinate axes the quotient is constant
  have haxis : ∀ e : ℤ × ℤ, e ≠ 0 → ℓ (toPlane e) = 0 := by
    intro e he
    have hinj : Function.Injective (fun n : ℕ => (n : ℤ) • e) := by
      intro m n hmn
      have h1 : ((m : ℤ) - n) • e = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.2 hmn
      rcases smul_eq_zero.1 h1 with h2 | h2
      · exact_mod_cast sub_eq_zero.1 h2
      · exact absurd h2 he
    have hcomp : Tendsto (fun n : ℕ => |ℓ (toPlane ((n : ℤ) • e))| / ‖toPlane ((n : ℤ) • e)‖) atTop
        (𝓝 0) := by
      refine H.comp ?_
      rw [← Nat.cofinite_eq_atTop]
      exact hinj.tendsto_cofinite
    have hne : ‖toPlane e‖ ≠ 0 := norm_ne_zero_iff.2 (Shape.toPlane_ne_zero he)
    have hconst : ∀ n : ℕ, 0 < n →
        |ℓ (toPlane ((n : ℤ) • e))| / ‖toPlane ((n : ℤ) • e)‖ = |ℓ (toPlane e)| / ‖toPlane e‖ := by
      intro n hn
      have hs : toPlane ((n : ℤ) • e) = (n : ℝ) • toPlane e := by
        ext i
        fin_cases i <;> simp [toPlane]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [hs, map_smul, norm_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs, abs_of_pos hn']
      rw [mul_div_mul_left _ _ hn'.ne']
    have hlim : Tendsto (fun n : ℕ => |ℓ (toPlane e)| / ‖toPlane e‖) atTop (𝓝 0) :=
      hcomp.congr' ((eventually_gt_atTop 0).mono hconst)
    have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
    have h3 : |ℓ (toPlane e)| = 0 := by
      rcases div_eq_zero_iff.1 h0.symm with h4 | h4
      · exact h4
      · exact absurd h4 hne
    exact abs_eq_zero.1 h3
  have h0 := haxis (1, 0) (by simp)
  have h1 := haxis (0, 1) (by simp)
  have hℓ0 : ℓ = 0 := by
    ext1 x
    have hx : x = x 0 • toPlane (1, 0) + x 1 • toPlane (0, 1) := by
      ext i
      fin_cases i <;> simp [toPlane]
    rw [hx, map_add, map_smul, map_smul, h0, h1]
    simp
  exact sub_eq_zero.1 hℓ0

/-- At a nonzero point of differentiability, the derivative of the norm is a supporting form. -/
theorem isSupporting_fderiv (μ : PlaneNorm) {u : Plane} (hu : u ≠ 0) (hd : DifferentiableAt ℝ μ.1 u) :
    IsSupporting μ (fderiv ℝ (⇑μ.1) u) :=
  (Convex.isSupportAt_fderiv μ.2 hu hd).isSupporting μ.2 hu

/-- Euler's identity at a nonzero point of differentiability: `Dμ(u) u = μ(u)`. -/
theorem fderiv_apply_self (μ : PlaneNorm) {u : Plane} (hu : u ≠ 0) (hd : DifferentiableAt ℝ μ.1 u) :
    fderiv ℝ (⇑μ.1) u u = μ.1 u :=
  (Convex.isSupportAt_fderiv μ.2 hu hd).2

end AhlbergHoffman.Ordinary.RaysLinearAux
