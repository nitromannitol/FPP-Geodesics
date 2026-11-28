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
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSupporting
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.TangentExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.FaceExtreme

/-!
# Description of `E_*`
Part III, Section 5.1 (every extreme point is a tangent form or an endpoint of a nontrivial supporting segment at a corner).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Description of `E_*`** (Part III, Section 5.1). A linear form is an extreme point of the dual ball
iff it is a tangent form or an endpoint of the supporting segment at a corner direction. -/
theorem mem_extremeSlopes_iff (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) :
    ρ ∈ extremeSlopes μ ↔ IsTangent μ ρ ∨
      ∃ u : Plane, IsCornerDirection μ u ∧ ρ ∈ (supportSet μ ((μ.1 u)⁻¹ • u)).extremePoints ℝ := by
  constructor
  · intro hρ
    have hρ' : ρ ∈ (dualBall μ).extremePoints ℝ := hρ
    obtain ⟨p, hp, hρp, hρle⟩ := isSupporting_of_mem_extremeSlopes μ ρ hρ
    have hρS : ρ ∈ supportSet μ p := ⟨⟨p, hp, hρp, hρle⟩, hρp⟩
    by_cases hsub : (supportSet μ p).Subsingleton
    · left
      refine ⟨p, hp, hρp, hρle, fun σ hσ => ?_⟩
      exact hsub ⟨⟨p, hp, hσ.1, hσ.2⟩, hσ.1⟩ hρS
    · right
      have hnt : (supportSet μ p).Nontrivial := Set.not_subsingleton_iff.1 hsub
      have hp0 : p ≠ 0 := by
        rintro rfl
        simp at hp
      have hnp : 0 < ‖p‖ := norm_pos_iff.2 hp0
      have hdual : supportSet μ p ⊆ dualBall μ := by
        intro r ⟨⟨_, _, _, hr⟩, _⟩ x
        by_cases hx : μ.1 x = 0
        · rw [μ.2 x hx, map_zero, map_zero]
        · have hpos : 0 < μ.1 x := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hx)
          have hn : μ.1 ((μ.1 x)⁻¹ • x) = 1 := by
            rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
              inv_mul_cancel₀ hx]
          have h1 := hr _ hn.le
          rw [map_smul, smul_eq_mul] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
          rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul, mul_one] at h2
          exact h2
      have hmu : μ.1 (‖p‖⁻¹ • p) = ‖p‖⁻¹ := by
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnp), hp, mul_one]
      have hp' : (μ.1 (‖p‖⁻¹ • p))⁻¹ • (‖p‖⁻¹ • p) = p := by
        rw [hmu, inv_inv, smul_smul, mul_inv_cancel₀ hnp.ne', one_smul]
      refine ⟨‖p‖⁻¹ • p, ⟨?_, ?_⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnp.ne']
      · rw [hp']
        exact ⟨hp, hnt⟩
      · rw [hp']
        exact inter_extremePoints_subset_extremePoints_of_subset hdual ⟨hρS, hρ'⟩
  · rintro (h | ⟨u, hu, hρu⟩)
    · exact mem_extremeSlopes_of_isTangent μ ρ h
    · exact extremePoints_supportSet_subset μ _ hu.2.1 hρu

end AhlbergHoffman.A2.Prescribed
