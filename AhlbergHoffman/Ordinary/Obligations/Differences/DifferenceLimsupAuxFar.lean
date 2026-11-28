/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Ordinary.Obligations.Differences.NormIncrement
public import AhlbergHoffman.Ordinary.Obligations.Differences.DifferenceLimsupAuxBounded

/-!
# The upper error for far terminals

Auxiliary lemmas for the upper error (Part I, Section 7): along a sequence with `|b n| → ∞`, `|z n| / |b n| → ∞`
and convergent directions `ẑ n → u`, `b̂ n → v`, the first secant (with `R n = ⌈|b n|⌉`) bounds the passage-time
difference by `Dμ(u) b n + o(|b n|)`, and the norm increment along the segment from `z n - b n` to `z n` equals
`Dμ(u) b n + o(|b n|)`; hence the upper error is `o(|b n|)`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.DifferenceLimsupAux

/-- **Far terminals.** Let `μ` be differentiable away from `0`, and suppose the first secant bound `hsec` holds at
`ω`. Along `b n, z n` with `|b n| → ∞`, `|z n| / |b n| → ∞` (as `C |b n| ≤ |z n|` eventually for every `C`),
`ẑ n → u` and `b̂ n → v`, the upper error is eventually at most `ε |b n|`. -/
theorem eventually_upperErr_le_of_far (μ : PlaneNorm)
    (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x) (ω : Config)
    (hsec : ∀ u : Plane, ‖u‖ = 1 → ∀ R : ℕ → ℕ, Tendsto R atTop atTop → ∀ (y z : ℕ → ℤ × ℤ) (v : Plane),
      Tendsto (fun n => (R n : ℝ)⁻¹ • toPlane (y n)) atTop (𝓝 v) →
      Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop → Tendsto (fun n => unitDir (z n)) atTop (𝓝 u) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (passageTime ω 0 (z n) : ℝ) - passageTime ω (y n) (z n) ≤ (fderiv ℝ (⇑μ.1) u v + ε) * R n)
    (b z : ℕ → ℤ × ℤ) (u v : Plane) (hu : ‖u‖ = 1)
    (hb : Tendsto (fun n => ‖toPlane (b n)‖) atTop atTop)
    (hz : ∀ C : ℝ, ∀ᶠ n in atTop, C * ‖toPlane (b n)‖ ≤ ‖toPlane (z n)‖)
    (hzu : Tendsto (fun n => unitDir (z n)) atTop (𝓝 u))
    (hbv : Tendsto (fun n => unitDir (b n)) atTop (𝓝 v)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, upperErr μ ω (b n) (z n) ≤ ε * ‖toPlane (b n)‖ := by
  set f : Plane →L[ℝ] ℝ := fderiv ℝ (⇑μ.1) u with hf
  set R : ℕ → ℕ := fun n => ⌈‖toPlane (b n)‖⌉₊ with hR
  have hbpos : ∀ᶠ n in atTop, 1 ≤ ‖toPlane (b n)‖ := hb.eventually_ge_atTop 1
  have hRge : ∀ n, ‖toPlane (b n)‖ ≤ R n := fun n => Nat.le_ceil _
  have hRlt : ∀ n, (R n : ℝ) < ‖toPlane (b n)‖ + 1 := fun n => Nat.ceil_lt_add_one (norm_nonneg _)
  have hRtend : Tendsto R atTop atTop := tendsto_nat_ceil_atTop.comp hb
  have hRreal : Tendsto (fun n => (R n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hRtend
  have hRpos : ∀ n, 1 ≤ ‖toPlane (b n)‖ → (0 : ℝ) < R n := fun n hn =>
    lt_of_lt_of_le (by linarith) (hRge n)
  -- the ratio `|b n| / R n` tends to `1`
  have hratio : Tendsto (fun n => ‖toPlane (b n)‖ / R n) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n => 1 - ((R n : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hRreal)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hbpos] with n hn
      have hp := hRpos n hn
      have := hRlt n
      show 1 - ((R n : ℝ))⁻¹ ≤ ‖toPlane (b n)‖ / R n
      rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
      linarith
    · filter_upwards [hbpos] with n hn
      show ‖toPlane (b n)‖ / R n ≤ 1
      rw [div_le_one (hRpos n hn)]
      exact hRge n
  have hbv' : Tendsto (fun n => ((R n : ℝ))⁻¹ • toPlane (b n)) atTop (𝓝 v) := by
    have h := hratio.smul hbv
    rw [one_smul] at h
    refine h.congr' ?_
    filter_upwards [hbpos] with n hn
    have hne : ‖toPlane (b n)‖ ≠ 0 := by linarith
    have hp := hRpos n hn
    have : ‖toPlane (b n)‖ / R n * ‖toPlane (b n)‖⁻¹ = ((R n : ℝ))⁻¹ := by field_simp
    show (‖toPlane (b n)‖ / R n) • (‖toPlane (b n)‖⁻¹ • toPlane (b n)) = _
    rw [smul_smul, this]
  have hzR : Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop := by
    refine tendsto_atTop.2 fun C => ?_
    filter_upwards [hbpos, hz (2 * max C 0)] with n hn hzn
    have hp := hRpos n hn
    rw [le_div_iff₀ hp]
    have h1 := hRlt n
    have hmax : 0 ≤ max C 0 := le_max_right _ _
    calc C * R n ≤ max C 0 * R n := mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le
      _ ≤ max C 0 * (2 * ‖toPlane (b n)‖) := mul_le_mul_of_nonneg_left (by linarith) hmax
      _ = 2 * max C 0 * ‖toPlane (b n)‖ := by ring
      _ ≤ _ := hzn
  have hS := hsec u hu R hRtend b z v hbv' hzR hzu (ε / 4) (by positivity)
  obtain ⟨δ, hδ, M, -, hM⟩ := abs_norm_sub_norm_sub_fderiv_le μ hd u hu (ε := ε / 4) (by positivity)
  have hη : 0 < ε / (4 * (‖f‖ + 1)) := by positivity
  have hv : ∀ᶠ n in atTop, ‖unitDir (b n) - v‖ < ε / (4 * (‖f‖ + 1)) := by
    have h := hbv
    rw [Metric.tendsto_nhds] at h
    filter_upwards [h _ hη] with n hn
    simpa [dist_eq_norm] using hn
  have hzδ : ∀ᶠ n in atTop, ‖unitDir (z n) - u‖ ≤ δ := by
    filter_upwards [hzu.eventually (Metric.closedBall_mem_nhds u hδ)] with n hn
    simpa [dist_eq_norm] using hn
  filter_upwards [hS, hbpos, hz M, hzδ, hv, hb.eventually_ge_atTop (4 * |f v| / ε + 1)] with
    n h1 hn1 hzM hzd hvn hbig
  have hinc := hM (toPlane (z n)) (toPlane (b n)) hzM hzd
  have hne : ‖toPlane (b n)‖ ≠ 0 := by linarith
  have hfb : f (toPlane (b n)) = ‖toPlane (b n)‖ * f (unitDir (b n)) := by
    calc f (toPlane (b n)) = f (‖toPlane (b n)‖ • (‖toPlane (b n)‖⁻¹ • toPlane (b n))) := by
          rw [smul_inv_smul₀ hne]
      _ = _ := by rw [map_smul, smul_eq_mul]; rfl
  have hfd : f v - f (unitDir (b n)) ≤ ε / 4 := by
    have h := f.le_opNorm (v - unitDir (b n))
    rw [map_sub, Real.norm_eq_abs, ← norm_neg (v - unitDir (b n)), neg_sub] at h
    have h2 : ‖f‖ * ‖unitDir (b n) - v‖ ≤ ‖f‖ * (ε / (4 * (‖f‖ + 1))) :=
      mul_le_mul_of_nonneg_left hvn.le (norm_nonneg _)
    have h3 : ‖f‖ * (ε / (4 * (‖f‖ + 1))) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg f]
    linarith [le_abs_self (f v - f (unitDir (b n)))]
  have hRb := hRge n
  have hRb' := hRlt n
  have hfv : f v * (R n - ‖toPlane (b n)‖) ≤ |f v| := by
    calc f v * (R n - ‖toPlane (b n)‖) ≤ |f v * (R n - ‖toPlane (b n)‖)| := le_abs_self _
      _ = |f v| * (R n - ‖toPlane (b n)‖) := by
          rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ R n - ‖toPlane (b n)‖)]
      _ ≤ |f v| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |f v| := mul_one _
  have hbd : ‖toPlane (b n)‖ * (f v - f (unitDir (b n))) ≤ ‖toPlane (b n)‖ * (ε / 4) :=
    mul_le_mul_of_nonneg_left hfd (norm_nonneg _)
  have hRe : ε / 4 * (R n : ℝ) ≤ ε / 4 * (‖toPlane (b n)‖ + 1) :=
    mul_le_mul_of_nonneg_left hRb'.le (by positivity)
  have hbig' : |f v| + ε / 4 ≤ ε / 4 * ‖toPlane (b n)‖ := by
    have h : 4 * |f v| / ε ≤ ‖toPlane (b n)‖ - 1 := by linarith
    rw [div_le_iff₀ hε] at h
    nlinarith
  have hid : (f v + ε / 4) * (R n : ℝ) - ‖toPlane (b n)‖ * f (unitDir (b n)) =
      f v * (R n - ‖toPlane (b n)‖) + ‖toPlane (b n)‖ * (f v - f (unitDir (b n))) + ε / 4 * R n := by
    ring
  rw [abs_le] at hinc
  unfold upperErr
  rw [hfb] at hinc
  rw [R418.toPlane_sub]
  nlinarith [hinc.1, hinc.2]

end AhlbergHoffman.Ordinary.DifferenceLimsupAux
