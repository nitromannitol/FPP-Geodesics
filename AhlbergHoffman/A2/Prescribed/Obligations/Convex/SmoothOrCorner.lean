/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Infra.Convex.Smooth

/-!
# Every unit direction is smooth or a corner
Part II, Section 1.2 (every boundary point is a differentiability point or a corner).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Every unit direction is smooth or a corner** (Part II, Section 1.2). -/
theorem isSmoothDirection_or_isCornerDirection (μ : PlaneNorm) (u : Plane) (hu : ‖u‖ = 1) :
    IsSmoothDirection μ u ∨ IsCornerDirection μ u := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hpos : 0 < μ.1 u := AhlbergHoffman.Convex.pos_of_ne_zero μ.2 hu0
  have hp : μ.1 ((μ.1 u)⁻¹ • u) = 1 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hn : (supportSet μ ((μ.1 u)⁻¹ • u)).Nonempty := by
    obtain ⟨r, hr⟩ := AhlbergHoffman.Convex.exists_isSupportAt μ.2 hu0
    refine ⟨r, hr.isSupporting μ.2 hu0, ?_⟩
    rw [map_smul, smul_eq_mul, hr.2, inv_mul_cancel₀ hpos.ne']
  by_cases hs : (supportSet μ ((μ.1 u)⁻¹ • u)).Subsingleton
  · exact Or.inl ⟨hu, hp, hn.choose, hs.eq_singleton_of_mem hn.choose_spec⟩
  · exact Or.inr ⟨hu, hp, Set.not_subsingleton_iff.1 hs⟩

end AhlbergHoffman.A2.Prescribed
