/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Staircase

/-!
# Extending a distant vertex inside a prescribed open cone
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open Planar R418
open Staircase

theorem exists_ray_in_open_cone {u : Plane} (hu : ‖u‖ = 1)
    {U : Set Plane} (hU : U ∈ 𝓝 u) (R : ℝ) :
    ∃ δ > 0, ∃ L : ℝ, ∀ z : ℤ × ℤ, L < ‖toPlane z‖ →
      dist (unitDir z) u < δ →
      ∃ e : ℕ → ℤ × ℤ, Planar.IsRay squareLattice e ∧ e 0 = z ∧
        ∀ n, R < ‖toPlane (e n)‖ ∧ unitDir (e n) ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let δ := min (ε / 8) (1 / 8 : ℝ)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε / 8 := min_le_left _ _
  have hδ₁ : δ ≤ 1 / 8 := min_le_right _ _
  have hu0 : u ≠ 0 := by intro he; rw [he, norm_zero] at hu; norm_num at hu
  have hD := directionLength_pos_of_ne_zero u hu0
  refine ⟨δ, hδ, max (2 * R) (4 / δ), fun z hz hzu => ?_⟩
  let a := ‖toPlane z‖
  have haR : 2 * R < a := (le_max_left _ _).trans_lt hz
  have haδ : 4 / δ < a := (le_max_right _ _).trans_lt hz
  have ha : 0 < a := (by positivity : (0 : ℝ) < 4 / δ).trans haδ
  have haδ' : 4 < a * δ := (div_lt_iff₀ hδ).mp haδ
  obtain ⟨e, he, he0, herr⟩ := exists_staircase_ray hu0 z
  refine ⟨e, he, he0, fun n => ?_⟩
  let t := (n : ℝ) / directionLength u
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg n) hD.le
  have hat : 0 < a + t := add_pos_of_pos_of_nonneg ha ht
  let b := (a + t) • u
  have hbn : ‖b‖ = a + t := by
    dsimp only [b]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hat, hu, mul_one]
  have hb0 : b ≠ 0 := norm_pos_iff.mp (hbn ▸ hat)
  have hbdir : ‖b‖⁻¹ • b = u := by
    rw [hbn]
    dsimp only [b]
    rw [smul_smul, inv_mul_cancel₀ hat.ne', one_smul]
  have hzdir : toPlane z = a • unitDir z := by
    rw [unitDir, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hzerr : ‖toPlane z - a • u‖ < a * δ := by
    conv_lhs => rw [hzdir]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_lt_mul_of_pos_left hzu ha
  have herr' : ‖toPlane (e n) - b‖ < 2 * a * δ := by
    have hdecomp : toPlane (e n) - b =
        (toPlane (e n) - (toPlane z + t • u)) + (toPlane z - a • u) := by
      dsimp only [b]
      rw [add_smul]
      abel
    calc
      ‖toPlane (e n) - b‖ ≤
          ‖toPlane (e n) - (toPlane z + t • u)‖ + ‖toPlane z - a • u‖ := by
            rw [hdecomp]; exact norm_add_le _ _
      _ ≤ 2 + ‖toPlane z - a • u‖ := add_le_add (herr n) le_rfl
      _ < 2 * a * δ := by linarith
  have hnorm := norm_sub_norm_le b (toPlane (e n))
  rw [hbn, norm_sub_rev] at hnorm
  have hE : R < ‖toPlane (e n)‖ := by
    have hsmall : 2 * a * δ ≤ a / 4 := by nlinarith only [hδ₁, ha.le]
    linarith
  have hdist : dist (unitDir (e n)) u ≤ 2 * ‖toPlane (e n) - b‖ / (a + t) := by
    have h := Trap.norm_unitDir_sub_le (a := toPlane (e n)) hb0
    rw [hbdir, hbn] at h
    exact h
  have hratio : 2 * ‖toPlane (e n) - b‖ / (a + t) < 4 * δ := by
    apply (div_lt_iff₀ hat).mpr
    nlinarith only [herr', ht, hδ.le]
  refine ⟨hE, hball ?_⟩
  change dist (unitDir (e n)) u < ε
  exact (hdist.trans_lt hratio).trans (by linarith)

end AhlbergHoffman.A2.PartA
