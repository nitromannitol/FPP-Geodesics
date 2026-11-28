/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common
public import AhlbergHoffman.Infra.Shape.Unique

/-!
# Deterministic facts on a Busemann function asymptotically linear to a slope

A Busemann function is additive, vanishes on the diagonal and, when asymptotically linear to `ρ`,
satisfies `B(0, n z) / n → ρ(z)`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux.Mean

theorem busemann_add {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ} (h : IsBusemann ω g B)
    (x y z : ℤ × ℤ) : B x z = B x y + B y z := by
  refine tendsto_nhds_unique (h x z) ?_
  have := (h x y).add (h y z)
  refine this.congr fun k => ?_
  ring

theorem busemann_self {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ} (h : IsBusemann ω g B)
    (x : ℤ × ℤ) : B x x = 0 := by
  refine tendsto_nhds_unique (h x x) ?_
  simp

theorem ratio_tendsto {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    {ρ : Plane →L[ℝ] ℝ} (hB : IsBusemann ω g B) (hl : BusemannLinearTo ω g ρ) (z : ℤ × ℤ) :
    Tendsto (fun n : ℕ => B 0 ((n : ℤ) • z) / (n : ℝ)) atTop (𝓝 (ρ (toPlane z))) := by
  obtain ⟨B', hB', ht⟩ := hl
  have hBB : ∀ y, B' 0 y = B 0 y := fun y => tendsto_nhds_unique (hB' 0 y) (hB 0 y)
  simp only [hBB] at ht
  by_cases hz : z = 0
  · subst hz
    have h0 : B 0 0 = 0 := busemann_self hB 0
    simp [h0, Shape.toPlane_zero]
  · have hv : toPlane z ≠ 0 := Shape.toPlane_ne_zero hz
    have hvn : 0 < ‖toPlane z‖ := norm_pos_iff.2 hv
    have hinj : Function.Injective (fun n : ℕ => n • z) := by
      intro n m h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      rw [Prod.smul_fst, Prod.smul_fst] at h1
      rw [Prod.smul_snd, Prod.smul_snd] at h2
      simp only [nsmul_eq_mul] at h1 h2
      by_cases h0 : z.1 = 0
      · have hz2 : z.2 ≠ 0 := fun h' => hz (Prod.ext h0 h')
        exact_mod_cast mul_right_cancel₀ hz2 h2
      · exact_mod_cast mul_right_cancel₀ h0 h1
    have hcof : Tendsto (fun n : ℕ => n • z) atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite
    have h1 := ht.comp hcof
    have h2 := h1.const_mul ‖toPlane z‖
    rw [mul_zero] at h2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply, Shape.toPlane_nsmul, natCast_zsmul, map_smul, smul_eq_mul,
      norm_smul, Real.norm_eq_abs]
    rw [show B 0 (n • z) / n - ρ (toPlane z) = (B 0 (n • z) - n * ρ (toPlane z)) / n by
      field_simp, abs_div, abs_of_pos hnR]
    field_simp

end AhlbergHoffman.A2.PartB.CornerFlux.Mean
