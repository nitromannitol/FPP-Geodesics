/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Fork counting helpers: the label of a Busemann function is unique (topic `ForkCount`)
-/

@[expose] public section

open Filter AhlbergHoffman AhlbergHoffman.R418

namespace AhlbergHoffman.Bigeo.Part2.ForkCount

theorem plane_ext_of_integer {δ : Plane →L[ℝ] ℝ} (h : ∀ z : ℤ × ℤ, δ (toPlane z) = 0) : δ = 0 := by
  have e0 : toPlane ((1 : ℤ), (0 : ℤ)) = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext i; fin_cases i <;> simp [toPlane]
  have e1 : toPlane ((0 : ℤ), (1 : ℤ)) = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [toPlane]
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_
  fin_cases i
  · simpa [e0] using h (1, 0)
  · simpa [e1] using h (0, 1)

/-- The label of an asymptotically linear Busemann function is unique. -/
theorem label_unique {ω : Config} {g : ℕ → ℤ × ℤ} {ρ ρ' : Plane →L[ℝ] ℝ}
    (h : BusemannLinearTo ω g ρ) (h' : BusemannLinearTo ω g ρ') : ρ = ρ' := by
  obtain ⟨B, hB, ht⟩ := h
  obtain ⟨B', hB', ht'⟩ := h'
  have hBB : B = B' := isBusemann_unique hB hB'
  subst hBB
  rw [← sub_eq_zero]
  apply plane_ext_of_integer
  intro z
  by_contra hz
  have hz0 : toPlane z ≠ 0 := by
    intro h0
    apply hz
    simp [h0]
  have hnorm : 0 < ‖toPlane z‖ := norm_pos_iff.2 hz0
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) • z := by
    intro a b hab
    have : toPlane z ≠ 0 := hz0
    have hz' : z ≠ 0 := fun h0 => this (by simp [h0, toPlane])
    have := smul_left_injective ℤ hz' hab
    exact_mod_cast this
  have t1 := ht.comp hinj.tendsto_cofinite
  have t2 := ht'.comp hinj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at t1 t2
  have hc : ∀ k : ℕ, 0 < k → |(ρ - ρ') (toPlane z)| / ‖toPlane z‖ ≤
      (|B 0 ((k : ℤ) • z) - ρ (toPlane ((k : ℤ) • z))| / ‖toPlane ((k : ℤ) • z)‖) +
      (|B 0 ((k : ℤ) • z) - ρ' (toPlane ((k : ℤ) • z))| / ‖toPlane ((k : ℤ) • z)‖) := by
    intro k hk
    have hy : toPlane ((k : ℤ) • z) = (k : ℝ) • toPlane z := by
      ext i; fin_cases i <;> simp [toPlane]
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    rw [hy, norm_smul, Real.norm_natCast, ← add_div]
    have : |(ρ - ρ') (toPlane z)| / ‖toPlane z‖ =
        |(ρ - ρ') ((k : ℝ) • toPlane z)| / (k * ‖toPlane z‖) := by
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hkpos]
      field_simp
    rw [this]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [sub_apply]
    calc |ρ ((k : ℝ) • toPlane z) - ρ' ((k : ℝ) • toPlane z)|
        ≤ |ρ ((k : ℝ) • toPlane z) - B 0 ((k : ℤ) • z)| + |B 0 ((k : ℤ) • z) - ρ' ((k : ℝ) • toPlane z)| :=
          abs_sub_le _ _ _
      _ = _ := by rw [abs_sub_comm (ρ _) (B 0 _)]
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds (t1.add t2)
    ((eventually_gt_atTop 0).mono fun k hk => hc k hk)
  simp only [add_zero] at hlim
  have : |(ρ - ρ') (toPlane z)| / ‖toPlane z‖ = 0 :=
    le_antisymm hlim (by positivity)
  rw [div_eq_zero_iff] at this
  rcases this with h0 | h0
  · exact hz (abs_eq_zero.1 h0)
  · exact hnorm.ne' h0
end AhlbergHoffman.Bigeo.Part2.ForkCount
