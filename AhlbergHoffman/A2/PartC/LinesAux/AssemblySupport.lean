/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.Infra.Convex.Circle
public import AhlbergHoffman.Infra.Convex.Smooth
public import Mathlib.Analysis.Convex.KreinMilman

/-! # Extreme supporting functionals for the stationary-line argument -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC.Assembly

/-- At every nonzero vector, the normalized supporting set has an extreme point. -/
theorem exists_extreme_support (μ : PlaneNorm) {u : Plane} (hu : u ≠ 0) :
    μ.1 ((μ.1 u)⁻¹ • u) = 1 ∧
      ∃ r ∈ (supportSet μ ((μ.1 u)⁻¹ • u)).extremePoints ℝ, r u = μ.1 u := by
  have hpos : 0 < μ.1 u := AhlbergHoffman.Convex.pos_of_ne_zero μ.2 hu
  have hp : μ.1 ((μ.1 u)⁻¹ • u) = 1 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
      inv_mul_cancel₀ hpos.ne']
  refine ⟨hp, ?_⟩
  have hc : IsCompact (supportSet μ ((μ.1 u)⁻¹ • u)) := by
    exact (AhlbergHoffman.Convex.isCompact_setOf_isSupporting μ.2).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  have hn : (supportSet μ ((μ.1 u)⁻¹ • u)).Nonempty := by
    obtain ⟨r, hr⟩ := AhlbergHoffman.Convex.exists_isSupportAt μ.2 hu
    refine ⟨r, hr.isSupporting μ.2 hu, ?_⟩
    rw [map_smul, smul_eq_mul, hr.2, inv_mul_cancel₀ hpos.ne']
  obtain ⟨r, hr⟩ := hc.extremePoints_nonempty hn
  refine ⟨r, hr, ?_⟩
  have he := (mem_supportSet.1 (extremePoints_subset hr)).2
  rw [map_smul, smul_eq_mul] at he
  calc
    r u = μ.1 u * ((μ.1 u)⁻¹ * r u) := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    _ = μ.1 u := by rw [he, mul_one]

end AhlbergHoffman.A2.PartC.Assembly
