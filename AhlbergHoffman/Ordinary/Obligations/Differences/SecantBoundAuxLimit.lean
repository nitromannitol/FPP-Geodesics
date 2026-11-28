/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.PassageTime
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Add
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.R418.Exist.MeanLimit
public import AhlbergHoffman.Ordinary.Core.Excess

/-!
# Helpers for the first secant

Source: Part I, Section 7. Two deterministic ingredients:

* `exists_nat_sub_le_fderiv_add`: differentiability of a norm at `u` gives an integer `A ≥ 1` with
  `μ(A u + v) - A μ(u) ≤ Dμ(u) v + ε`;
* `eventually_sub_le_of_scale`: on an environment satisfying the box shape estimate and the excess estimate (7.3), at
  every integer scale `A ≥ 1`, `T(0, z) - T(y, z) ≤ (μ(A u + v) - A μ(u) + ε) R` for all large `n`.
-/

public section

open Filter Topology

namespace AhlbergHoffman.Ordinary.SecantBoundAux

/-- Differentiability at `u` of a norm gives an integer scale `A ≥ 1` with
`μ(A u + v) - A μ(u) ≤ Dμ(u) v + ε`, since `μ(A u + v) - A μ(u) = A (μ(u + v / A) - μ(u))`. -/
theorem exists_nat_sub_le_fderiv_add (μ : PlaneNorm) (u v : Plane) (hd : DifferentiableAt ℝ (⇑μ.1) u)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℕ, 1 ≤ A ∧ μ.1 ((A : ℝ) • u + v) - A * μ.1 u ≤ fderiv ℝ (⇑μ.1) u v + ε := by
  have h1 : HasFDerivAt (⇑μ.1) (fderiv ℝ (⇑μ.1) u) u := hd.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have h1' : HasFDerivAt (⇑μ.1) (fderiv ℝ (⇑μ.1) u) (u + (0 : ℝ) • v) := by simpa using h1
  have h2 : HasDerivAt (fun t : ℝ => μ.1 (u + t • v)) (fderiv ℝ (⇑μ.1) u v) 0 :=
    h1'.comp_hasDerivAt (0 : ℝ) hl
  have h3 := h2.tendsto_slope_zero_right
  have h4 : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have h5 := (h3.comp h4).eventually (gt_mem_nhds (lt_add_of_pos_right (fderiv ℝ (⇑μ.1) u v) hε))
  obtain ⟨A, hA1, hA2⟩ := (h5.and (eventually_ge_atTop 1)).exists
  refine ⟨A, hA2, ?_⟩
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA2
  have hhom : μ.1 ((A : ℝ) • u + v) = A * μ.1 (u + ((A : ℝ)⁻¹) • v) := by
    have : (A : ℝ) • u + v = (A : ℝ) • (u + ((A : ℝ)⁻¹) • v) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hApos.ne', one_smul]
    rw [this, map_smul_eq_mul, Real.norm_natCast]
  simp only [Function.comp_apply, zero_add, smul_eq_mul, inv_inv, zero_smul, add_zero] at hA1
  rw [hhom]
  linarith

/-- Deterministic triangle bound: `T(0, z) - T(y, z) ≤ T(p, y) - T(p, 0) + L_0(p, z)`. -/
theorem sub_le_passageTime_sub_add_passExcess (ω : Config) (p y z : ℤ × ℤ) :
    (passageTime ω 0 z : ℝ) - passageTime ω y z ≤
      (passageTime ω p y : ℝ) - passageTime ω p 0 + passExcess ω 0 p z := by
  have h : (passageTime ω p z : ℝ) ≤ passageTime ω p y + passageTime ω y z := by
    exact_mod_cast Shape.passageTime_triangle ω p y z
  unfold passExcess
  linarith

/-- **The first secant at a fixed integer scale `A`** (Part I, Section 7). Assume the box shape estimate and the
excess estimate (7.3) hold in the environment `ω`. Then for every integer `A ≥ 1` and `ε > 0`, for all large `n`,
`T(0, z n) - T(y n, z n) ≤ (μ(A u + v) - A μ(u) + ε) R n`. -/
theorem eventually_sub_le_of_scale (μ : PlaneNorm) (ω : Config)
    (hbox : ∀ C : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (Shape.supNorm x : ℝ) ≤ C * m → (Shape.supNorm y : ℝ) ≤ C * m →
        |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * m)
    (hexc : ∀ u : Plane, ‖u‖ = 1 → ∀ R : ℕ → ℕ, Tendsto R atTop atTop → ∀ p z : ℕ → ℤ × ℤ,
      (∃ C : ℝ, ∀ n, ‖toPlane (p n) + (R n : ℝ) • u‖ ≤ C) →
      Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop →
      Tendsto (fun n => unitDir (z n)) atTop (𝓝 u) →
      Tendsto (fun n => passExcess ω 0 (p n) (z n) / R n) atTop (𝓝 0))
    (u : Plane) (hu : ‖u‖ = 1) (R : ℕ → ℕ) (hR : Tendsto R atTop atTop) (y z : ℕ → ℤ × ℤ) (v : Plane)
    (hy : Tendsto (fun n => (R n : ℝ)⁻¹ • toPlane (y n)) atTop (𝓝 v))
    (hz : Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop)
    (hzu : Tendsto (fun n => unitDir (z n)) atTop (𝓝 u)) (A : ℕ) (hA : 1 ≤ A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (passageTime ω 0 (z n) : ℝ) - passageTime ω (y n) (z n) ≤
      (μ.1 ((A : ℝ) • u + v) - A * μ.1 u + ε) * R n := by
  classical
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  -- lattice points near `-A R u`
  choose p hp using fun n : ℕ => R418.Exist.exists_round_point (-((A : ℝ) * (R n : ℝ)) • u)
  have hR' : Tendsto (fun n => A * R n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ hA) hR
  have hpb : ∀ n, ‖toPlane (p n) + ((A * R n : ℕ) : ℝ) • u‖ ≤ 1 := fun n => by
    have h := hp n
    have e : toPlane (p n) + ((A * R n : ℕ) : ℝ) • u = toPlane (p n) - (-((A : ℝ) * (R n : ℝ)) • u) := by
      push_cast
      module
    rw [e]
    exact h
  have hz' : Tendsto (fun n => ‖toPlane (z n)‖ / ((A * R n : ℕ) : ℝ)) atTop atTop := by
    have h := hz.atTop_div_const hApos
    refine h.congr fun n => ?_
    push_cast
    rw [div_div, mul_comm]
  have hex := hexc u hu (fun n => A * R n) hR' p z ⟨1, hpb⟩ hz' hzu
  have hex2 : Tendsto (fun n => passExcess ω 0 (p n) (z n) / R n) atTop (𝓝 0) := by
    have h := hex.const_mul (A : ℝ)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    push_cast
    rw [← mul_div_assoc, mul_div_mul_left _ _ hApos.ne']
  have hRpos : ∀ᶠ n in atTop, (1 : ℝ) ≤ R n := by
    filter_upwards [hR.eventually_ge_atTop 1] with n hn
    exact_mod_cast hn
  have h_exc : ∀ᶠ n in atTop, passExcess ω 0 (p n) (z n) ≤ ε / 4 * R n := by
    have h := hex2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
    filter_upwards [h, hRpos] with n h1 h2
    have hR0 : (0 : ℝ) < R n := by linarith
    rw [div_lt_iff₀ hR0] at h1
    linarith
  -- the box
  have hbx := hR.eventually (hbox (A + ⌈‖v‖⌉₊ + 2) (ε / 8) (by positivity))
  have h_y : ∀ᶠ n in atTop, ‖toPlane (y n)‖ ≤ (‖v‖ + 1) * R n := by
    have h1 := hy.norm.eventually (gt_mem_nhds (lt_add_one ‖v‖))
    filter_upwards [h1, hRpos] with n h1 h2
    have hR0 : (0 : ℝ) < R n := by linarith
    rw [norm_smul, norm_inv, Real.norm_natCast, inv_mul_lt_iff₀ hR0] at h1
    linarith
  -- limits of the normalized quantities
  have hb : Tendsto (fun n => (R n : ℝ)⁻¹ • (toPlane (p n) + ((A * R n : ℕ) : ℝ) • u)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => (R n : ℝ)⁻¹) (fun n => ?_)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hR))
    rw [norm_smul, norm_inv, Real.norm_natCast]
    calc (R n : ℝ)⁻¹ * ‖toPlane (p n) + ((A * R n : ℕ) : ℝ) • u‖ ≤ (R n : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (hpb n) (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = (R n : ℝ)⁻¹ := mul_one _
  have hpR : Tendsto (fun n => (R n : ℝ)⁻¹ • toPlane (p n)) atTop (𝓝 (-((A : ℝ) • u))) := by
    have h2 := hb.sub_const ((A : ℝ) • u)
    rw [zero_sub] at h2
    refine h2.congr' ?_
    filter_upwards [hRpos] with n hn
    have hR0 : (R n : ℝ) ≠ 0 := by positivity
    have e : (R n : ℝ)⁻¹ * (A * R n) = A := by field_simp
    rw [smul_add, smul_smul]
    push_cast
    rw [e]
    abel
  have hyp : Tendsto (fun n => (R n : ℝ)⁻¹ • (toPlane (y n) - toPlane (p n))) atTop
      (𝓝 (v + (A : ℝ) • u)) := by
    have h := hy.sub hpR
    rw [sub_neg_eq_add] at h
    refine h.congr fun n => ?_
    rw [smul_sub]
  have hp0 : Tendsto (fun n => (R n : ℝ)⁻¹ • (toPlane 0 - toPlane (p n))) atTop (𝓝 ((A : ℝ) • u)) := by
    have h := hpR.neg
    rw [neg_neg] at h
    refine h.congr fun n => ?_
    rw [Shape.toPlane_zero, zero_sub, smul_neg]
  have hcont : Continuous μ.1 := AhlbergHoffman.Convex.continuous_seminorm μ.1
  have ha1 := ((hcont.tendsto _).comp hyp).eventually
    (gt_mem_nhds (lt_add_of_pos_right (μ.1 (v + (A : ℝ) • u)) (by positivity : (0 : ℝ) < ε / 4)))
  have hb1 := ((hcont.tendsto _).comp hp0).eventually
    (lt_mem_nhds (sub_lt_self (μ.1 ((A : ℝ) • u)) (by positivity : (0 : ℝ) < ε / 4)))
  have hsum : μ.1 ((A : ℝ) • u + v) = μ.1 (v + (A : ℝ) • u) := by rw [add_comm]
  have hAu : μ.1 ((A : ℝ) • u) = A * μ.1 u := by
    rw [map_smul_eq_mul, Real.norm_natCast]
  filter_upwards [hbx, h_exc, h_y, ha1, hb1, hRpos] with n hbxn hexn hyn ha hb' hRn
  have hR0 : (0 : ℝ) < R n := by linarith
  -- supNorm bounds
  have hnp : ‖toPlane (p n)‖ ≤ A * R n + 1 := by
    have h1 := norm_sub_le (toPlane (p n) + ((A * R n : ℕ) : ℝ) • u) (((A * R n : ℕ) : ℝ) • u)
    rw [add_sub_cancel_right, norm_smul, hu, mul_one, Real.norm_natCast] at h1
    have h2 := hpb n
    push_cast at h1 h2
    linarith
  have hC1 : (A : ℝ) + 2 ≤ ((A + ⌈‖v‖⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ⌈‖v‖⌉₊]
  have hC2 : ‖v‖ + 1 ≤ ((A + ⌈‖v‖⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil ‖v‖, (Nat.cast_nonneg (α := ℝ) A)]
  have hsp : (Shape.supNorm (p n) : ℝ) ≤ ((A + ⌈‖v‖⌉₊ + 2 : ℕ) : ℝ) * R n := by
    refine (Shape.supNorm_le_norm_toPlane _).trans ?_
    nlinarith
  have hsy : (Shape.supNorm (y n) : ℝ) ≤ ((A + ⌈‖v‖⌉₊ + 2 : ℕ) : ℝ) * R n := by
    refine (Shape.supNorm_le_norm_toPlane _).trans (hyn.trans ?_)
    exact mul_le_mul_of_nonneg_right hC2 hR0.le
  have hs0 : (Shape.supNorm (0 : ℤ × ℤ) : ℝ) ≤ ((A + ⌈‖v‖⌉₊ + 2 : ℕ) : ℝ) * R n := by
    have : Shape.supNorm (0 : ℤ × ℤ) = 0 := by simp [Shape.supNorm]
    rw [this, Nat.cast_zero]
    positivity
  have hT1 := hbxn (p n) (y n) hsp hsy
  have hT2 := hbxn (p n) 0 hsp hs0
  rw [abs_le] at hT1 hT2
  -- normalized values
  have hm1 : μ.1 (toPlane (y n) - toPlane (p n)) =
      R n * μ.1 ((R n : ℝ)⁻¹ • (toPlane (y n) - toPlane (p n))) := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    field_simp
  have hm2 : μ.1 (toPlane 0 - toPlane (p n)) =
      R n * μ.1 ((R n : ℝ)⁻¹ • (toPlane 0 - toPlane (p n))) := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    field_simp
  have hmain := sub_le_passageTime_sub_add_passExcess ω (p n) (y n) (z n)
  rw [hm1] at hT1
  rw [hm2] at hT2
  simp only [Function.comp_apply] at ha hb'
  rw [hAu] at hb'
  rw [hsum]
  have e1 := mul_le_mul_of_nonneg_left ha.le hR0.le
  have e2 := mul_le_mul_of_nonneg_left hb'.le hR0.le
  linarith [hT1.2, hT2.1]

end AhlbergHoffman.Ordinary.SecantBoundAux
