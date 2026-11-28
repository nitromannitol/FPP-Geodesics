/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.Obligations.Busemann

/-!
# Uniform linear bounds along canonical rays and the sublinear cone offsets

Deterministic estimates for `ae_confined_sublinear`: the gap between `μ` and a supporting functional away from its
contact arc (`gap_cone`), the uniform calibration bound along the canonical rays of a coalescing family
(`uniform_calib`), and the cone offset `o(n)` on `|z| ≤ L n` (`offset_of_lam`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

theorem gap_cone (μ : PlaneNorm) {lam : Plane →L[ℝ] ℝ} (hl : IsSupporting μ lam) (e₁ e₂ : Plane)
    (s : ℝ) (hs : 0 < s)
    (hsec : ∀ d ∈ contactArc μ lam, 2 * s * |⟪e₁, d⟫| < ⟪e₂, d⟫) :
    ∃ m > 0, ∀ v : Plane, μ.1 v - lam v < m * ‖v‖ → s * |⟪e₁, v⟫| ≤ ⟪e₂, v⟫ := by
  have hle : ∀ q, lam q ≤ μ.1 q := Convex.IsSupporting.le μ.2 hl
  let K : Set Plane := Metric.sphere 0 1 ∩ {d | ⟪e₂, d⟫ ≤ s * |⟪e₁, d⟫|}
  have hK : IsCompact K :=
    (isCompact_sphere (0 : Plane) 1).inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have hcont : Continuous fun d => μ.1 d - lam d :=
    (Convex.continuous_seminorm μ.1).sub lam.continuous
  have hpos : ∃ m > 0, ∀ d ∈ K, m ≤ μ.1 d - lam d := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨d, hd, hmin⟩ := hK.exists_isMinOn h hcont.continuousOn
    refine ⟨μ.1 d - lam d, ?_, fun x hx => hmin hx⟩
    rcases (sub_nonneg.2 (hle d)).lt_or_eq with h1 | h1
    · exact h1
    exfalso
    have hc : d ∈ contactArc μ lam := ⟨by simpa using hd.1, by linarith⟩
    have h3 := hsec d hc
    have h2 : ⟪e₂, d⟫ ≤ s * |⟪e₁, d⟫| := hd.2
    have h4 : 0 ≤ |⟪e₁, d⟫| := abs_nonneg _
    nlinarith
  obtain ⟨m, hm, hmK⟩ := hpos
  refine ⟨m, hm, fun v hv => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  have hv0 : v ≠ 0 := by rintro rfl; simp at hcon
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hu : ‖v‖⁻¹ • v ∈ K := by
    refine ⟨by simp [norm_smul, hn.ne'], ?_⟩
    show ⟪e₂, ‖v‖⁻¹ • v⟫ ≤ s * |⟪e₁, ‖v‖⁻¹ • v⟫|
    rw [inner_smul_right, inner_smul_right, abs_mul, abs_of_pos (inv_pos.2 hn)]
    have := mul_le_mul_of_nonneg_left hcon.le (inv_nonneg.2 hn.le)
    linarith
  have h1 := hmK _ hu
  rw [map_smul_eq_mul, map_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn), smul_eq_mul,
    ← mul_sub] at h1
  have h2 : m * ‖v‖ ≤ μ.1 v - lam v := by
    have := mul_le_mul_of_nonneg_left h1 hn.le
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at this
    linarith
  linarith
theorem uniform_calib {ω : Config} {μ : PlaneNorm} {lam : Plane →L[ℝ] ℝ}
    (hT : ∀ δ > 0, ∃ K, 0 ≤ K ∧ ∀ x y : ℤ × ℤ,
      |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤
        δ * (‖toPlane x‖ + ‖toPlane y‖) + K)
    (G : ℤ × ℤ → ℕ → ℤ × ℤ) (hG : ∀ z, G z ∈ rays ω z ∧ BusemannLinearTo ω (G z) lam)
    (huniq : ∀ z g, g ∈ rays ω z → BusemannLinearTo ω g lam → g = G z)
    (hco : ∀ x y, R418.Coalesce (G x) (G y)) :
    ∀ δ > 0, ∃ K, 0 ≤ K ∧ ∀ z : ℤ × ℤ, ∀ g ∈ rays ω z, BusemannLinearTo ω g lam → ∀ k : ℕ,
      |μ.1 (toPlane (g k) - toPlane z) - lam (toPlane (g k) - toPlane z)| ≤
        δ * (‖toPlane z‖ + ‖toPlane (g k)‖) + K := by
  intro δ hδ
  obtain ⟨B, hB, hlin⟩ := (hG 0).2
  have hBz : ∀ z, IsBusemann ω (G z) B := fun z => R418.IsBusemann.of_coalesce hB (hco 0 z)
  obtain ⟨K1, hK1, hK1b⟩ := R418.exists_bound_of_tendsto
    (f := fun y => B 0 y - lam (toPlane y)) hlin (half_pos (half_pos hδ))
  obtain ⟨K2, hK2, hK2b⟩ := hT (δ / 4) (by positivity)
  refine ⟨2 * K1 + K2, by positivity, fun z g hg hlg k => ?_⟩
  have hgz := huniq z g hg hlg
  have hBg : IsBusemann ω g B := hgz ▸ hBz z
  have hcal := R418.isBusemann_calibration hBg hg.2 (Nat.zero_le k)
  rw [hg.1] at hcal
  have hadd := R418.isBusemann_add hBg 0 z (g k)
  have e1 := hK1b (g k)
  have e2 := hK1b z
  have e3 := hK2b z (g k)
  have hl : lam (toPlane (g k) - toPlane z) = lam (toPlane (g k)) - lam (toPlane z) := map_sub _ _ _
  rw [hl]
  rw [abs_le] at e1 e2 e3 ⊢
  have hz0 := norm_nonneg (toPlane z)
  have hk0 := norm_nonneg (toPlane (g k))
  constructor <;> nlinarith [hcal, hadd]
theorem offset_of_lam {ω : Config} {μ : PlaneNorm} {lam : Plane →L[ℝ] ℝ} {e₁ e₂ : Plane} {s : ℝ}
    (hs : 0 < s) (hl : IsSupporting μ lam)
    (hsec : ∀ d ∈ contactArc μ lam, 2 * s * |⟪e₁, d⟫| < ⟪e₂, d⟫)
    (hU : ∀ δ > 0, ∃ K, 0 ≤ K ∧ ∀ z : ℤ × ℤ, ∀ g ∈ rays ω z, BusemannLinearTo ω g lam →
      ∀ k : ℕ, |μ.1 (toPlane (g k) - toPlane z) - lam (toPlane (g k) - toPlane z)| ≤
        δ * (‖toPlane z‖ + ‖toPlane (g k)‖) + K)
    (L η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℤ × ℤ, ‖toPlane z‖ ≤ L * n → ∀ g ∈ rays ω z,
      BusemannLinearTo ω g lam → ∀ k : ℕ,
      s * |⟪e₁, toPlane (g k) - toPlane z⟫| - (s * ‖e₁‖ + ‖e₂‖) * η * n ≤
        ⟪e₂, toPlane (g k) - toPlane z⟫ := by
  obtain ⟨m, hm, hgap⟩ := gap_cone μ hl e₁ e₂ s hs hsec
  set A : ℝ := 2 * max L 0 / η + 1 with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ 2 * max L 0 / η := by positivity
    linarith
  have hA0 : 0 < A := by linarith
  obtain ⟨K, hK0, hK⟩ := hU (m / (4 * A)) (by positivity)
  filter_upwards [eventually_gt_atTop ⌈2 * K / (m * η)⌉₊, eventually_ge_atTop 1] with n hn hn1
  intro z hz g hg hlg k
  have hKn : 2 * K / (m * η) < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
  rw [div_lt_iff₀ (by positivity)] at hKn
  set v : Plane := toPlane (g k) - toPlane z with hv
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hLn : L * n ≤ max L 0 * n := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  by_cases hcase : η * n ≤ ‖v‖
  · have hvpos : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hcase
    have hw : ‖toPlane (g k)‖ ≤ ‖toPlane z‖ + ‖v‖ := by
      have : toPlane (g k) = toPlane z + v := by rw [hv]; abel
      rw [this]; exact norm_add_le _ _
    have hsum : ‖toPlane z‖ + ‖toPlane (g k)‖ ≤ A * ‖v‖ := by
      have h1 : 2 * ‖toPlane z‖ + ‖v‖ ≤ A * ‖v‖ := by
        have : 2 * (max L 0 * n) ≤ 2 * max L 0 / η * ‖v‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hη]
          nlinarith [le_max_right L 0]
        rw [hA]; nlinarith
      linarith
    have hb := hK z g hg hlg k
    have hKv : K ≤ m / 2 * ‖v‖ := by
      have : K < m * η * n / 2 := by linarith
      have h2 : m * η * n / 2 ≤ m / 2 * ‖v‖ := by nlinarith
      linarith
    have hd : m / (4 * A) * (‖toPlane z‖ + ‖toPlane (g k)‖) ≤ m / 4 * ‖v‖ := by
      calc m / (4 * A) * (‖toPlane z‖ + ‖toPlane (g k)‖) ≤ m / (4 * A) * (A * ‖v‖) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = m / 4 * ‖v‖ := by field_simp
    have hlt : μ.1 v - lam v < m * ‖v‖ := by
      have := (abs_le.1 hb).2
      nlinarith
    have := hgap v hlt
    have hpos : 0 ≤ (s * ‖e₁‖ + ‖e₂‖) * η * n := by positivity
    linarith
  · push Not at hcase
    have c1 : |⟪e₁, v⟫| ≤ ‖e₁‖ * ‖v‖ := abs_real_inner_le_norm _ _
    have c2 : -(‖e₂‖ * ‖v‖) ≤ ⟪e₂, v⟫ := by
      have := abs_real_inner_le_norm e₂ v
      linarith [neg_abs_le ⟪e₂, v⟫]
    have : (s * ‖e₁‖ + ‖e₂‖) * ‖v‖ ≤ (s * ‖e₁‖ + ‖e₂‖) * (η * n) :=
      mul_le_mul_of_nonneg_left hcase.le (by positivity)
    nlinarith
end AhlbergHoffman.Bigeo.Part1
