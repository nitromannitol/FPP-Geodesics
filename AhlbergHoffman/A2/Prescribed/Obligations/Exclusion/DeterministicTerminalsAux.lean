/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal

/-!
# Helpers for `exists_deterministic_terminals_of_extreme`

* `detApprox_tangent_direction`: a tangent form `r` is the unique supporting form at a boundary point
  `p`; then `‖p‖⁻¹ • p` is a smooth direction with `supportSet μ ((μ u)⁻¹ • u) = {r}`;
* `detApprox_tendsto_max`: a sequence tending to a set of directions along the terminal filter
  escapes every box.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- A tangent form `r` is the unique supporting form at a boundary point `p`; then
`u = ‖p‖⁻¹ • p` is a smooth direction with `supportSet μ ((μ u)⁻¹ • u) = {r}`. -/
theorem detApprox_tangent_direction (μ : PlaneNorm) {r : Plane →L[ℝ] ℝ} (hT : IsTangent μ r) :
    ∃ u : Plane, IsSmoothDirection μ u ∧ supportSet μ ((μ.1 u)⁻¹ • u) = {r} := by
  obtain ⟨p, hp1, hrp, hrB, huniq⟩ := hT
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp1
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp0
  have hμu : μ.1 (‖p‖⁻¹ • p) = ‖p‖⁻¹ := by
    rw [map_smul_eq_mul, hp1, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (norm_nonneg p))]
  have hpu : (μ.1 (‖p‖⁻¹ • p))⁻¹ • (‖p‖⁻¹ • p) = p := by
    rw [hμu, inv_inv, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hsupp : supportSet μ p = {r} := by
    ext σ
    constructor
    · rintro ⟨⟨p', -, -, hσB⟩, hσp⟩
      exact huniq σ ⟨hσp, hσB⟩
    · intro h
      rw [mem_singleton_iff] at h
      subst h
      exact ⟨⟨p, hp1, hrp, hrB⟩, hrp⟩
  refine ⟨‖p‖⁻¹ • p, ⟨?_, ?_⟩, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [hpu]
    exact ⟨hp1, r, hsupp⟩
  · rw [hpu]
    exact hsupp

/-- A sequence of lattice points tending to a set `U` along the terminal filter escapes every box. -/
theorem detApprox_tendsto_max {U : Set Plane} {z : ℕ → ℤ × ℤ}
    (h : Tendsto z atTop (terminalFilter U)) :
    Tendsto (fun k => max |(z k).1| |(z k).2|) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [h (terminalTail_mem_terminalFilter U b.toNat)] with k hk
  have h1 : ((b.toNat + 1 : ℕ) : ℤ) < max |(z k).1| |(z k).2| := hk.1
  have h2 : b ≤ ((b.toNat + 1 : ℕ) : ℤ) := by
    push_cast
    have := Int.self_le_toNat b
    omega
  exact (h2.trans_lt h1).le

end AhlbergHoffman.A2.Prescribed
