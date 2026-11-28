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

/-!
# Tangent forms are extreme
Part III, Section 5.1 ("the exposed points are exactly the tangent forms").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Tangent forms are extreme** (Part III, Section 5.1). -/
theorem mem_extremeSlopes_of_isTangent (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) (hρ : IsTangent μ ρ) :
    ρ ∈ extremeSlopes μ := by
  obtain ⟨p, hp, hρp, hρle, huniq⟩ := hρ
  -- a functional bounded by `1` on the unit ball lies in the dual ball
  have hdual : ∀ r : Plane →L[ℝ] ℝ, (∀ q : Plane, μ.1 q ≤ 1 → r q ≤ 1) → r ∈ dualBall μ := by
    intro r hr x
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
  -- a dual-ball element equal to `1` at `p` is bounded by `1` on the unit ball
  have hsupp : ∀ r : Plane →L[ℝ] ℝ, r ∈ dualBall μ →
      ∀ q : Plane, μ.1 q ≤ 1 → r q ≤ 1 := fun r hr q hq => (hr q).trans hq
  refine mem_extremePoints.mpr ⟨hdual ρ hρle, fun a ha b hb hseg => ?_⟩
  obtain ⟨s, t, hs, ht, hst, hcomb⟩ := hseg
  have hap : a p ≤ 1 := hp ▸ ha p
  have hbp : b p ≤ 1 := hp ▸ hb p
  have hcp : s * a p + t * b p = 1 := by
    rw [← hρp, ← hcomb]
    simp
  have hsa : 0 ≤ s * (1 - a p) := mul_nonneg hs.le (sub_nonneg.2 hap)
  have htb : 0 ≤ t * (1 - b p) := mul_nonneg ht.le (sub_nonneg.2 hbp)
  have hsa0 : s * (1 - a p) = 0 := by nlinarith
  have htb0 : t * (1 - b p) = 0 := by nlinarith
  have hap1 : a p = 1 := by
    rcases mul_eq_zero.mp hsa0 with h | h
    · exact absurd h hs.ne'
    · linarith
  have hbp1 : b p = 1 := by
    rcases mul_eq_zero.mp htb0 with h | h
    · exact absurd h ht.ne'
    · linarith
  exact ⟨huniq a ⟨hap1, hsupp a ha⟩, huniq b ⟨hbp1, hsupp b hb⟩⟩

end AhlbergHoffman.A2.Prescribed
