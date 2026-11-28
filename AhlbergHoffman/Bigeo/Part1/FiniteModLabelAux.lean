/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ToPlane

/-!
# Part 1 helpers: uniqueness of the linear label up to bounded perturbation

If two Busemann functions differ by at most a constant `C` and are asymptotically linear to `ρ`, `ρ'`,
then `ρ = ρ'`.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1

open Filter Topology

theorem toPlane_nsmul (n : ℤ) (p : ℤ × ℤ) : toPlane (n • p) = (n : ℝ) • toPlane p := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem eq_zero_of_asymp_diff (B B' : ℤ × ℤ → ℝ) (ρ ρ' : Plane →L[ℝ] ℝ) (C : ℝ)
    (hB : Tendsto (fun y : ℤ × ℤ => |B y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (hB' : Tendsto (fun y : ℤ × ℤ => |B' y - ρ' (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (hC : ∀ y, |B' y - B y| ≤ C) (p : ℤ × ℤ) (hp : p ≠ 0) : ρ (toPlane p) = ρ' (toPlane p) := by
  have hc : 0 < ‖toPlane p‖ := by
    rw [norm_pos_iff]
    intro h
    apply hp
    have h1 := congrArg (fun v : Plane => v 0) h
    have h2 := congrArg (fun v : Plane => v 1) h
    simp [toPlane] at h1 h2
    exact Prod.ext h1 h2
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℤ × ℤ, ∀ n, q n = (n : ℤ) • p := ⟨fun n => (n : ℤ) • p, fun _ => rfl⟩
  have hq' : ∀ n : ℕ, toPlane (q n) = (n : ℝ) • toPlane p := fun n => by
    rw [hq, toPlane_nsmul]; simp
  have hinj : Function.Injective (q) := by
    intro m n h
    have : (m : ℤ) • p = (n : ℤ) • p := by rw [← hq, ← hq]; exact h
    have h3 := smul_left_injective ℤ hp this
    exact_mod_cast h3
  have hT : Tendsto (q) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite
  have a := hB.comp hT
  have b := hB'.comp hT
  have c : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have s := (((a.add b).const_mul ‖toPlane p‖).add c)
  have key : Tendsto (fun _ : ℕ => |ρ (toPlane p) - ρ' (toPlane p)|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using s)
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hq', map_smul, norm_smul, Real.norm_natCast, smul_eq_mul]
    have hN : (0 : ℝ) < n * ‖toPlane p‖ := by positivity
    have e1 := hC (q n)
    have h3 : n * |ρ (toPlane p) - ρ' (toPlane p)| ≤
        |B (q n) - n * ρ (toPlane p)| + |B' (q n) - n * ρ' (toPlane p)| + C := by
      have h4 : n * |ρ (toPlane p) - ρ' (toPlane p)| =
          |(B' (q n) - n * ρ' (toPlane p)) - (B (q n) - n * ρ (toPlane p)) -
            (B' (q n) - B (q n))| := by
        rw [← abs_of_pos hnr, ← abs_mul, abs_of_pos hnr]
        congr 1; ring
      rw [h4]
      calc _ ≤ |(B' (q n) - n * ρ' (toPlane p)) - (B (q n) - n * ρ (toPlane p))| +
              |B' (q n) - B (q n)| := abs_sub _ _
        _ ≤ (|B' (q n) - n * ρ' (toPlane p)| + |B (q n) - n * ρ (toPlane p)|) + C := by
            gcongr; exact abs_sub _ _
        _ = _ := by ring
    have h5 : |ρ (toPlane p) - ρ' (toPlane p)| ≤
        (|B (q n) - n * ρ (toPlane p)| + |B' (q n) - n * ρ' (toPlane p)| + C) / n := by
      rw [le_div_iff₀ hnr]; linarith
    refine h5.trans (le_of_eq ?_)
    field_simp
  have h0 : |ρ (toPlane p) - ρ' (toPlane p)| ≤ 0 := ge_of_tendsto' key (fun _ => le_refl _)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

theorem eq_of_asymp_diff (B B' : ℤ × ℤ → ℝ) (ρ ρ' : Plane →L[ℝ] ℝ) (C : ℝ)
    (hB : Tendsto (fun y : ℤ × ℤ => |B y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (hB' : Tendsto (fun y : ℤ × ℤ => |B' y - ρ' (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (hC : ∀ y, |B' y - B y| ≤ C) : ρ = ρ' := by
  have h1 := eq_zero_of_asymp_diff B B' ρ ρ' C hB hB' hC (1, 0) (by simp)
  have h2 := eq_zero_of_asymp_diff B B' ρ ρ' C hB hB' hC (0, 1) (by simp)
  have e1 : toPlane ((1 : ℤ), (0 : ℤ)) = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [toPlane]
  have e2 : toPlane ((0 : ℤ), (1 : ℤ)) = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [toPlane]
  rw [e1] at h1
  rw [e2] at h2
  ext x
  have hx : x = x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [hx, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

end AhlbergHoffman.Bigeo.Part1
