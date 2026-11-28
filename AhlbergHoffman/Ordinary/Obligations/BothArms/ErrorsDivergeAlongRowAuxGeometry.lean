/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.R418.Basic.Plane

/-!
# The errors diverge along the row: geometry and growth estimates

Auxiliary lemmas for `tendsto_sub_busemann_cofinite`. Write `e = toPlane (1, 0)`.

* `row_pos`: for a supporting form `ρ` whose contact lies in the open upper half-plane, the four numbers
  `μ(±e) ± ρ(±e)` that occur as the linear growth rates of the two errors are positive: `ρ ≤ μ` everywhere, and
  `±e` are unit vectors with second coordinate `0`, hence lie outside the contact arc, so `ρ(±e) < μ(±e)`.
* `tendsto_sub_cocycle`: a cocycle `B` that is asymptotically linear to `σ` and the rooted shape asymptotics at
  `u` give `T(y, u) - B(y, u) ≥ c |n| - C` along `y = o + (n, 0)`, where `c` is the smaller of the growth rates
  `μ(±e) + σ(±e)`; so the difference tends to `+∞` as `|n| → ∞`.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace AhlbergHoffman.Ordinary.ErrorsDivergeAlongRowAux

open AhlbergHoffman

/-- The row direction has Euclidean norm `1`. -/
lemma norm_toPlane_one_zero : ‖toPlane ((1 : ℤ), (0 : ℤ))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [toPlane]

/-- A point of the row `(n, 0)` is `n` times the row direction. -/
lemma toPlane_row (n : ℤ) : toPlane ((n : ℤ), (0 : ℤ)) = (n : ℝ) • toPlane ((1 : ℤ), (0 : ℤ)) := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- A supporting form is dominated by the norm. -/
lemma le_of_isSupporting {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ) (q : Plane) :
    ρ q ≤ μ.1 q := by
  obtain ⟨p, -, -, hle⟩ := hρ
  rcases eq_or_ne (μ.1 q) 0 with h0 | h0
  · have hq : q = 0 := μ.2 q h0
    simp [hq]
  · have hpos : 0 < μ.1 q := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm h0)
    have h1 := hle ((μ.1 q)⁻¹ • q) (by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ h0])
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hpos, mul_one] at h1
    exact h1

/-- A unit vector with vanishing second coordinate lies strictly below the supporting form. -/
lemma lt_of_unit_horizontal {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ)
    (hρc : ∀ u ∈ contactArc μ ρ, 0 < u 1) {e : Plane} (he : ‖e‖ = 1) (he1 : e 1 = 0) :
    ρ e < μ.1 e := by
  refine lt_of_le_of_ne (le_of_isSupporting hρ e) fun h => ?_
  have := hρc e ⟨he, h.symm⟩
  linarith

/-- The four growth rates of the two errors along the row are positive. -/
lemma row_pos {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ)
    (hρc : ∀ u ∈ contactArc μ ρ, 0 < u 1) :
    (0 < μ.1 (toPlane (1, 0)) + ρ (toPlane (1, 0)) ∧ 0 < μ.1 (-toPlane (1, 0)) + ρ (-toPlane (1, 0))) ∧
      (0 < μ.1 (toPlane (1, 0)) + (-ρ) (toPlane (1, 0)) ∧
        0 < μ.1 (-toPlane (1, 0)) + (-ρ) (-toPlane (1, 0))) := by
  have h1 : ρ (toPlane (1, 0)) < μ.1 (toPlane (1, 0)) :=
    lt_of_unit_horizontal hρ hρc norm_toPlane_one_zero (by simp [toPlane])
  have h2 : ρ (-toPlane (1, 0)) < μ.1 (-toPlane (1, 0)) :=
    lt_of_unit_horizontal hρ hρc (by rw [norm_neg]; exact norm_toPlane_one_zero) (by simp [toPlane])
  rw [map_neg ρ, map_neg_eq_map] at h2 ⊢
  simp only [neg_apply, map_neg]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Along the row, the rate at which a form and the norm grow together is at least the smaller of the two
growth rates at `±e`. -/
lemma main_term_le {μ : PlaneNorm} {σ : Plane →L[ℝ] ℝ} {c : ℝ}
    (hpos : c ≤ μ.1 (toPlane (1, 0)) + σ (toPlane (1, 0)))
    (hneg : c ≤ μ.1 (-toPlane (1, 0)) + σ (-toPlane (1, 0))) (n : ℤ) :
    c * |(n : ℝ)| ≤ μ.1 ((n : ℝ) • toPlane (1, 0)) + σ ((n : ℝ) • toPlane (1, 0)) := by
  rw [map_smul_eq_mul, map_smul, smul_eq_mul, Real.norm_eq_abs]
  rw [map_neg_eq_map, map_neg] at hneg
  rcases le_or_gt 0 (n : ℝ) with hn | hn
  · rw [abs_of_nonneg hn]
    nlinarith
  · rw [abs_of_neg hn]
    nlinarith

/-- **Linear growth of an error along the row.** Let `B` be a cocycle that is asymptotically linear to `σ`, and
`T(u, ·)` satisfy the rooted shape asymptotics at `u`. If `μ(±e) + σ(±e) > 0`, then `T(y, u) - B(y, u)` tends to
`+∞` along `y = o + (n, 0)` as `|n| → ∞`. -/
lemma tendsto_sub_cocycle (ω : Config) (μ : PlaneNorm) (σ : Plane →L[ℝ] ℝ)
    (hshape : ∀ x : ℤ × ℤ, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (B : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hB : Tendsto (fun y : ℤ × ℤ => |B 0 y - σ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (hc : ∀ x y z : ℤ × ℤ, B x z = B x y + B y z)
    (hpos : 0 < μ.1 (toPlane (1, 0)) + σ (toPlane (1, 0)))
    (hneg : 0 < μ.1 (-toPlane (1, 0)) + σ (-toPlane (1, 0))) (u o : ℤ × ℤ) :
    Tendsto (fun n : ℤ => (passageTime ω (o + (n, 0)) u : ℝ) - B (o + (n, 0)) u) cofinite atTop := by
  set e : Plane := toPlane (1, 0) with he
  set c : ℝ := min (μ.1 e + σ e) (μ.1 (-e) + σ (-e)) with hc_def
  have hc0 : 0 < c := lt_min hpos hneg
  have hε : 0 < c / 4 := by positivity
  obtain ⟨K1, hK1, hK1'⟩ := R418.exists_bound_of_tendsto
    (f := fun z => (passageTime ω u (u + z) : ℝ) - μ.1 (toPlane z)) (hshape u) hε
  obtain ⟨K2, hK2, hK2'⟩ := R418.exists_bound_of_tendsto
    (f := fun y => B 0 y - σ (toPlane y)) hB hε
  have he1 : ‖e‖ = 1 := norm_toPlane_one_zero
  set C : ℝ := μ.1 (toPlane (o - u)) + c / 4 * ‖toPlane (o - u)‖ + K1 + |σ (toPlane o)| +
    c / 4 * ‖toPlane o‖ + K2 + |B 0 u| with hC
  have hpt : ∀ n : ℤ, c / 2 * |(n : ℝ)| + -C ≤
      (passageTime ω (o + (n, 0)) u : ℝ) - B (o + (n, 0)) u := by
    intro n
    have hB' : B (o + (n, 0)) u = B 0 u - B 0 (o + (n, 0)) := by
      have := hc 0 (o + (n, 0)) u
      linarith
    rw [hB', Shape.passageTime_symm ω (o + (n, 0)) u]
    have A : |(passageTime ω u (o + (n, 0)) : ℝ) - μ.1 (toPlane (o + (n, 0) - u))| ≤
        c / 4 * ‖toPlane (o + (n, 0) - u)‖ + K1 := by
      have h := hK1' (o + (n, 0) - u)
      beta_reduce at h
      rwa [show u + (o + (n, 0) - u) = o + (n, 0) by abel] at h
    have A' := (abs_le.1 A).1
    have A2 := hK2' (o + (n, 0))
    have A2' := (abs_le.1 A2).1
    have hz : toPlane (o + (n, 0) - u) = toPlane (o - u) + (n : ℝ) • e := by
      rw [show o + (n, 0) - u = (o - u) + (n, 0) by abel, R418.toPlane_add, toPlane_row]
    have hy : toPlane (o + (n, 0)) = toPlane o + (n : ℝ) • e := by
      rw [R418.toPlane_add, toPlane_row]
    have hμ : μ.1 ((n : ℝ) • e) - μ.1 (toPlane (o - u)) ≤ μ.1 (toPlane (o - u) + (n : ℝ) • e) := by
      have := map_sub_le_add μ.1 (toPlane (o - u) + (n : ℝ) • e) (toPlane (o - u))
      rw [add_sub_cancel_left] at this
      linarith
    have hn1 : ‖toPlane (o + (n, 0) - u)‖ ≤ ‖toPlane (o - u)‖ + |(n : ℝ)| := by
      rw [hz]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, he1, mul_one, Real.norm_eq_abs]
    have hn2 : ‖toPlane (o + (n, 0))‖ ≤ ‖toPlane o‖ + |(n : ℝ)| := by
      rw [hy]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, he1, mul_one, Real.norm_eq_abs]
    have hσ : σ (toPlane (o + (n, 0))) = σ (toPlane o) + σ ((n : ℝ) • e) := by
      rw [hy, map_add]
    have hmain := main_term_le (μ := μ) (σ := σ) (c := c) (min_le_left _ _) (min_le_right _ _) n
    have m1 := mul_le_mul_of_nonneg_left hn1 hε.le
    have m2 := mul_le_mul_of_nonneg_left hn2 hε.le
    have m3 := neg_abs_le (σ (toPlane o))
    have m4 := neg_abs_le (B 0 u)
    have m5 := le_abs_self (B 0 u)
    rw [hz] at A' m1
    rw [hσ] at A2'
    simp only [hC]
    linarith
  have habs : Tendsto (fun n : ℤ => |(n : ℝ)|) cofinite atTop := by
    exact (tendsto_norm_cocompact_atTop.comp Int.tendsto_coe_cofinite).congr fun n => Real.norm_eq_abs _
  refine tendsto_atTop_mono hpt ?_
  exact (habs.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds

end AhlbergHoffman.Ordinary.ErrorsDivergeAlongRowAux
