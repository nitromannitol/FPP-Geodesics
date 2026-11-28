/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Infra.Shape.Lattice
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Obligations.Differences.NearlyMinimizingDirectionsAuxGeometry

/-!
# The scale-`d` estimate for nearly minimizing paths

Source: Part I, Section 7 ((7.5): directions of nearly minimizing paths).

On an environment satisfying the box shape estimate (M) and the uniform bound (7.4), a supporting functional `ρ` at
`z - x` satisfies `μ(w - x) - ρ(w - x) ≤ ε d` for all large `n`, where `d = |w - x|`, as soon as `|x| = O(d)` and the
excess `T(x, w) + T(w, z) - T(x, z)` is `o(d)`: support at `z - x` gives
`μ(w - x) - ρ(w - x) ≤ μ(w - x) - μ(z - x) + μ(z - w)`, and (7.4) and (M) at scale `d` bound the right side by the
excess plus `o(d)`.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.NearlyMinimizingDirectionsAux

/-- **The scale-`d` estimate.** Under (M), (7.4) and the hypotheses of (7.5), every functional `ρ ≤ μ` with equality at
`z n - x n` satisfies `μ(w n - x n) - ρ(w n - x n) ≤ ε d_n` for all large `n`. -/
theorem eventually_support_gap_le (μ : PlaneNorm) (ω : Config)
    (hbox : ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (Shape.supNorm x : ℝ) ≤ A * m → (Shape.supNorm y : ℝ) ≤ A * m →
        |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * m)
    (hdiff : ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ a b z : ℤ × ℤ,
      Shape.supNorm a ≤ A * R → Shape.supNorm b ≤ A * R →
      |(passageTime ω a z : ℝ) - passageTime ω b z - μ.1 (toPlane (z - a)) + μ.1 (toPlane (z - b))| ≤ ε * R)
    {x w z : ℕ → ℤ × ℤ}
    (hd : Tendsto (fun n => ‖toPlane (w n - x n)‖) atTop atTop)
    (hC : ∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * ‖toPlane (w n - x n)‖)
    (hexc : Tendsto (fun n => passExcess ω (w n) (x n) (z n) / ‖toPlane (w n - x n)‖) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : Plane →L[ℝ] ℝ, (∀ q, ρ q ≤ μ.1 q) →
      ρ (toPlane (z n - x n)) = μ.1 (toPlane (z n - x n)) →
      μ.1 (toPlane (w n - x n)) - ρ (toPlane (w n - x n)) ≤ ε * ‖toPlane (w n - x n)‖ := by
  obtain ⟨C, hC⟩ := hC
  set A : ℕ := ⌈C⌉₊ + 1 with hAdef
  have hA : C + 1 ≤ (A : ℝ) := by
    rw [hAdef, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil C]
  have hR : Tendsto (fun n => ⌈‖toPlane (w n - x n)‖⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp hd
  have h1 := hR.eventually (hbox A (ε / 16) (by positivity))
  have h2 := hR.eventually (hdiff A (ε / 16) (by positivity))
  filter_upwards [h1, h2, hexc.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)),
    hd.eventually_ge_atTop 1] with n hn1 hn2 hn3 hn4 ρ hρ1 hρ2
  set d : ℝ := ‖toPlane (w n - x n)‖ with hd_def
  have hd0 : 0 < d := by linarith
  have hRd : d ≤ (⌈d⌉₊ : ℝ) := Nat.le_ceil d
  have hRd2 : (⌈d⌉₊ : ℝ) ≤ 2 * d := by
    have := Nat.ceil_lt_add_one hd0.le
    linarith
  have hAd : (A : ℝ) * d ≤ A * (⌈d⌉₊ : ℝ) :=
    mul_le_mul_of_nonneg_left hRd (by positivity)
  have hxn : ‖toPlane (x n)‖ ≤ A * (⌈d⌉₊ : ℝ) :=
    (hC n).trans ((mul_le_mul_of_nonneg_right (by linarith) hd0.le).trans hAd)
  have hwn : ‖toPlane (w n)‖ ≤ A * (⌈d⌉₊ : ℝ) := by
    have e : toPlane (w n) = toPlane (w n - x n) + toPlane (x n) := by
      rw [toPlane_sub]
      abel
    have h3 := norm_add_le (toPlane (w n - x n)) (toPlane (x n))
    rw [← e] at h3
    have h4 := hC n
    have h5 : (C + 1) * d ≤ A * d := mul_le_mul_of_nonneg_right hA hd0.le
    nlinarith
  have hxb : (Shape.supNorm (x n) : ℝ) ≤ A * (⌈d⌉₊ : ℝ) := (Shape.supNorm_le_norm_toPlane _).trans hxn
  have hwb : (Shape.supNorm (w n) : ℝ) ≤ A * (⌈d⌉₊ : ℝ) := (Shape.supNorm_le_norm_toPlane _).trans hwn
  have hxb' : Shape.supNorm (x n) ≤ A * ⌈d⌉₊ := by exact_mod_cast hxb
  have hwb' : Shape.supNorm (w n) ≤ A * ⌈d⌉₊ := by exact_mod_cast hwb
  have e1 := hn1 (x n) (w n) hxb hwb
  have e2 := hn2 (x n) (w n) (z n) hxb' hwb'
  rw [← toPlane_sub] at e1
  rw [abs_le] at e1 e2
  have hzw : toPlane (z n - x n) = toPlane (z n - w n) + toPlane (w n - x n) := by
    simp only [toPlane_sub]
    abel
  have hρlin : ρ (toPlane (z n - x n)) = ρ (toPlane (z n - w n)) + ρ (toPlane (w n - x n)) := by
    rw [hzw, map_add]
  have hρzw := hρ1 (toPlane (z n - w n))
  unfold passExcess at hn3
  rw [div_lt_iff₀ hd0] at hn3
  have hη : ε / 16 * (⌈d⌉₊ : ℝ) ≤ ε / 16 * (2 * d) :=
    mul_le_mul_of_nonneg_left hRd2 (by positivity)
  linarith [e1.1, e2.2]

end AhlbergHoffman.Ordinary.NearlyMinimizingDirectionsAux
