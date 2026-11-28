/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Obligations.Calibration.CalUpper
public import AhlbergHoffman.R418.Basic.Plane
public import AhlbergHoffman.R418.Basic.Cocycle
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Shape.Norm

/-!
# Helpers for the realization of tangent forms

Deterministic ingredients of `ae_exists_ray_busemannLinearTo_of_isTangent`
(Part III, Section 5.1):

* a tangent form `r` is the unique supporting form at `u / μ(u)` for a unit vector `u`;
* a sequence converging to the terminal filter `z → {u}` has `|z_n| → ∞` and `z_n / |z_n| → u`;
* a one-sided comparison `f ≤ b + c` of two asymptotically linear functions bounds the slopes;
* a Busemann function with a linear asymptote `ρ`, bounded above by a calibrating field that is
  asymptotically `r`, has `ρ = r` (the one-sign argument of Part II, Section 2).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- A tangent form is the unique supporting form at `u / μ(u)` for a unit vector `u`. -/
theorem realizeTangent_exists_unit_supportSet {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsTangent μ r) : ∃ u : Plane, ‖u‖ = 1 ∧ supportSet μ ((μ.1 u)⁻¹ • u) = {r} := by
  obtain ⟨p, hp1, hrp, hrle, huniq⟩ := hr
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp1
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  refine ⟨‖p‖⁻¹ • p, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpn.ne']
  · have hμu : μ.1 (‖p‖⁻¹ • p) = ‖p‖⁻¹ := by
      rw [map_smul_eq_mul, hp1, mul_one, norm_inv, norm_norm]
    have hpu : (μ.1 (‖p‖⁻¹ • p))⁻¹ • (‖p‖⁻¹ • p) = p := by
      rw [hμu, inv_inv, smul_smul, mul_inv_cancel₀ hpn.ne', one_smul]
    rw [hpu]
    ext σ
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, _, _, hσle⟩, hσp⟩
      exact huniq σ ⟨hσp, hσle⟩
    · rintro rfl
      exact ⟨⟨p, hp1, hrp, hrle⟩, hrp⟩

/-- A sequence tending to the terminal filter `z → {u}` has `|z_n| → ∞` and `z_n / |z_n| → u`. -/
theorem realizeTangent_tendsto_of_terminalFilter {u : Plane} {z : ℕ → ℤ × ℤ}
    (h : Tendsto z atTop (terminalFilter {u})) :
    Tendsto (fun n => ‖toPlane (z n)‖) atTop atTop ∧
      Tendsto (fun n => unitDir (z n)) atTop (𝓝 u) := by
  have h' := (terminalFilter_hasBasis {u}).tendsto_right_iff.mp h
  refine ⟨?_, ?_⟩
  · rw [tendsto_atTop]
    intro R
    filter_upwards [h' ⌈R⌉₊ trivial] with n hn
    have h1 := (mem_terminalTail.mp hn).1
    have hR : R ≤ ((⌈R⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil R]
    rcases lt_max_iff.mp h1 with h1 | h1
    · have h2 : (((⌈R⌉₊ + 1 : ℕ) : ℤ) : ℝ) < ((|(z n).1| : ℤ) : ℝ) := by exact_mod_cast h1
      rw [Int.cast_abs] at h2
      have h3 := Shape.abs_fst_le_norm_toPlane (z n)
      have h4 : (((⌈R⌉₊ + 1 : ℕ) : ℤ) : ℝ) = ((⌈R⌉₊ + 1 : ℕ) : ℝ) := by simp
      linarith
    · have h2 : (((⌈R⌉₊ + 1 : ℕ) : ℤ) : ℝ) < ((|(z n).2| : ℤ) : ℝ) := by exact_mod_cast h1
      rw [Int.cast_abs] at h2
      have h3 := Shape.abs_snd_le_norm_toPlane (z n)
      have h4 : (((⌈R⌉₊ + 1 : ℕ) : ℤ) : ℝ) = ((⌈R⌉₊ + 1 : ℕ) : ℝ) := by simp
      linarith
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    filter_upwards [h' j trivial] with n hn
    have h2 := (mem_terminalTail.mp hn).2
    rw [Metric.infDist_singleton] at h2
    push_cast at h2
    exact h2.trans hj

/-- If `f ≤ b + c` and `f`, `b` are asymptotically linear to `ρ`, `r`, then `ρ ≤ r` on the lattice. -/
theorem realizeTangent_apply_le_of_asymp {f b : ℤ × ℤ → ℝ} {ρ r : Plane →L[ℝ] ℝ}
    (hf : R418.AsympLinearTo f ρ) (hb : R418.AsympLinearTo b r) {c : ℝ}
    (hfb : ∀ y, f y ≤ b y + c) (v : ℤ × ℤ) : ρ (toPlane v) ≤ r (toPlane v) := by
  by_contra hne
  replace hne := not_le.mp hne
  have hd : 0 < ρ (toPlane v) - r (toPlane v) := sub_pos.mpr hne
  set d := ρ (toPlane v) - r (toPlane v) with hd_def
  have hs : 0 < ‖toPlane v‖ + 1 := by positivity
  set s := ‖toPlane v‖ + 1 with hs_def
  obtain ⟨K1, hK1, hb1⟩ := R418.exists_bound_of_tendsto (f := fun y => f y - ρ (toPlane y)) hf
    (show 0 < d / (8 * s) by positivity)
  obtain ⟨K2, hK2, hb2⟩ := R418.exists_bound_of_tendsto (f := fun y => b y - r (toPlane y)) hb
    (show 0 < d / (8 * s) by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (K1 + K2 + |c|) / d)
  have hn' : 2 * (K1 + K2 + |c|) < (n : ℝ) * d := (div_lt_iff₀ hd).mp hn
  have hnorm : ‖toPlane (n • v)‖ = n * ‖toPlane v‖ := by
    rw [← natCast_zsmul, R418.toPlane_zsmul, norm_smul]
    simp
  have hmap (t : Plane →L[ℝ] ℝ) : t (toPlane (n • v)) = n * t (toPlane v) := by
    rw [← natCast_zsmul, R418.toPlane_zsmul, map_smul, smul_eq_mul, Int.cast_natCast]
  have h1 := hb1 (n • v)
  have h2 := hb2 (n • v)
  have h3 := hfb (n • v)
  rw [hnorm] at h1 h2
  have h4 : f (n • v) - ρ (toPlane (n • v)) ≥ -(|f (n • v) - ρ (toPlane (n • v))|) := neg_abs_le _
  have h5 : b (n • v) - r (toPlane (n • v)) ≤ |b (n • v) - r (toPlane (n • v))| := le_abs_self _
  have hsmall : d / (8 * s) * ((n : ℝ) * ‖toPlane v‖) ≤ d / 8 * n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 8 * s)]
    have hnv := norm_nonneg (toPlane v)
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hdn : 0 ≤ d * n := by positivity
    rw [hs_def]
    nlinarith
  have hc : c ≤ |c| := le_abs_self c
  have h6 : (n : ℝ) * d = ρ (toPlane (n • v)) - r (toPlane (n • v)) := by
    rw [hmap ρ, hmap r, hd_def]; ring
  nlinarith

/-- A continuous linear form on the plane is determined by its values at the lattice points. -/
theorem realizeTangent_eq_of_apply_eq {ρ r : Plane →L[ℝ] ℝ}
    (h : ∀ v : ℤ × ℤ, ρ (toPlane v) = r (toPlane v)) : ρ = r := by
  have h0 : ρ Convex.e0 = r Convex.e0 := by
    have he : toPlane (1, 0) = Convex.e0 := by ext i; fin_cases i <;> simp [toPlane]
    simpa only [he] using h (1, 0)
  have h1 : ρ Convex.e1 = r Convex.e1 := by
    have he : toPlane (0, 1) = Convex.e1 := by ext i; fin_cases i <;> simp [toPlane]
    simpa only [he] using h (0, 1)
  ext u
  conv_lhs => rw [Convex.decomp u]
  conv_rhs => rw [Convex.decomp u]
  simp only [map_add, map_smul, h0, h1]

/-- **One-sign argument** (Part II, Section 2; Part III, Section 5.1). Let a dominated additive
field `b` calibrate a ray `g` from `x`, with `b(0, y) = r(y) + o(|y|)`. If the Busemann function of `g`
is linear to some `ρ`, then it is linear to `r`: the Busemann function is bounded above by `b`
(`eq:cal-upper`), which gives `ρ ≤ r` on the lattice, hence `ρ = r` by applying this to `-y`. -/
theorem realizeTangent_busemannLinearTo_of_field {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) {b : ℤ × ℤ → ℤ × ℤ → ℝ} (hbc : IsCocycle b) (hbd : IsDominated ω b)
    (hcal : Calibrates ω b g) {r : Plane →L[ℝ] ℝ}
    (hbr : Tendsto (fun y : ℤ × ℤ => |b 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    {ρ : Plane →L[ℝ] ℝ} (hρ : BusemannLinearTo ω g ρ) : BusemannLinearTo ω g r := by
  obtain ⟨B, hB, hBρ⟩ := hρ
  have hup := Faces.isBusemann_le_of_calibrates ω b hbc hbd x g hg hcal B hB
  have hBc : IsCocycle B := isCocycle_of_isBusemann hB
  have hfb : ∀ y, B 0 y ≤ b 0 y + (B 0 x + b x 0) := by
    intro y
    have h1 := hBc 0 x y
    have h2 := hbc x 0 y
    have h3 := hup y
    linarith
  have hle : ∀ v : ℤ × ℤ, ρ (toPlane v) ≤ r (toPlane v) := fun v =>
    realizeTangent_apply_le_of_asymp hBρ hbr hfb v
  have heq : ρ = r := by
    refine realizeTangent_eq_of_apply_eq fun v => le_antisymm (hle v) ?_
    have h := hle (-v)
    rw [R418.toPlane_neg, map_neg, map_neg] at h
    linarith
  subst heq
  exact ⟨B, hB, hBρ⟩

end AhlbergHoffman.A2.Prescribed
