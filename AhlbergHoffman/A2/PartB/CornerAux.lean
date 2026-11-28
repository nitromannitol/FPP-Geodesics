/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Infra.Convex.Circle
public import AhlbergHoffman.Statements.ContactArc

/-!
# Geometric endpoint facts for the corner direction

Supporting functionals form a circle. The lemmas here approximate either endpoint of a strict
counterclockwise arc by supporting functionals inside that arc.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB

private noncomputable def slopeComplex (r : Plane →L[ℝ] ℝ) : ℂ :=
  ⟨r (toPlane (1, 0)), r (toPlane (0, 1))⟩

private def directionComplex (u : Plane) : ℂ := ⟨u 0, u 1⟩

private noncomputable def unitGrad (r : Plane →L[ℝ] ℝ) : Plane :=
  ‖Convex.grad r‖⁻¹ • Convex.grad r

private lemma toPlane_e0 : toPlane (1, 0) = Convex.e0 := by
  ext i
  fin_cases i <;> simp [toPlane, Convex.e0]

private lemma toPlane_e1 : toPlane (0, 1) = Convex.e1 := by
  ext i
  fin_cases i <;> simp [toPlane, Convex.e1]

private lemma grad_coordinates (r : Plane →L[ℝ] ℝ) :
    (Convex.grad r) 0 = r (toPlane (1, 0)) ∧
      (Convex.grad r) 1 = r (toPlane (0, 1)) := by
  constructor
  · rw [← Convex.inner_grad, toPlane_e0, Convex.inner_eq]
    simp [Convex.e0]
  · rw [← Convex.inner_grad, toPlane_e1, Convex.inner_eq]
    simp [Convex.e1]

private lemma grad_eq_norm_smul_unitGrad {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) :
    Convex.grad r = ‖Convex.grad r‖ • unitGrad r := by
  have hr' : Convex.IsSupporting μ.1 r := hr
  have hgrad : Convex.grad r ≠ 0 := Convex.grad_ne_zero (Convex.IsSupporting.ne_zero hr')
  dsimp [unitGrad]
  rw [smul_smul]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 hgrad)]
  simp

private lemma directionComplex_smul (c : ℝ) (u : Plane) :
    directionComplex (c • u) = (c : ℂ) * directionComplex u := by
  apply Complex.ext <;> simp [directionComplex, Complex.mul_re, Complex.mul_im]

private lemma slopeComplex_eq_gradComplex (r : Plane →L[ℝ] ℝ) :
    slopeComplex r = directionComplex (Convex.grad r) := by
  obtain ⟨h0, h1⟩ := grad_coordinates r
  apply Complex.ext
  · simp [slopeComplex, directionComplex, h0]
  · simp [slopeComplex, directionComplex, h1]

private lemma directionComplex_norm (u : Plane) :
    ‖directionComplex u‖ = ‖u‖ := by
  rw [Complex.norm_def]
  change Real.sqrt (u 0 * u 0 + u 1 * u 1) = ‖u‖
  calc
    _ = Real.sqrt (u 0 ^ 2 + u 1 ^ 2) := by congr 1; ring
    _ = Real.sqrt (‖u‖ ^ 2) := by congr 1; simpa using (Convex.norm_sq_eq u).symm
    _ = ‖u‖ := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg u)]

private lemma unitGrad_norm {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) : ‖unitGrad r‖ = 1 := by
  have hr' : Convex.IsSupporting μ.1 r := hr
  let H := Convex.supportingHomeomorph μ.2
  have hs : ‖(H ⟨r, hr'⟩ : Plane)‖ = 1 := by
    simp
  rw [Convex.supportingHomeomorph_apply μ.2 ⟨r, hr'⟩] at hs
  simpa [unitGrad] using hs

private lemma slopeComplex_eq_norm_mul_directionComplex {μ : PlaneNorm}
    {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r) :
    slopeComplex r = (‖Convex.grad r‖ : ℂ) * directionComplex (unitGrad r) := by
  have hgrad : directionComplex (Convex.grad r) =
      (‖Convex.grad r‖ : ℂ) * directionComplex (unitGrad r) := by
    calc
      directionComplex (Convex.grad r) = directionComplex (‖Convex.grad r‖ • unitGrad r) :=
        congrArg directionComplex (grad_eq_norm_smul_unitGrad hr)
      _ = (‖Convex.grad r‖ : ℂ) * directionComplex (unitGrad r) :=
        directionComplex_smul _ _
  rw [slopeComplex_eq_gradComplex, hgrad]

private lemma arg_slopeComplex_eq_arg_normalDir {μ : PlaneNorm}
    {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r) :
    Complex.arg (slopeComplex r) = Complex.arg (directionComplex (unitGrad r)) := by
  rw [slopeComplex_eq_norm_mul_directionComplex hr]
  rw [show (‖Convex.grad r‖ : ℂ) * directionComplex (unitGrad r) =
      directionComplex (unitGrad r) * (‖Convex.grad r‖ : ℂ) by ring]
  have hr' : Convex.IsSupporting μ.1 r := hr
  exact Complex.arg_mul_real
    (norm_pos_iff.2 (Convex.grad_ne_zero (Convex.IsSupporting.ne_zero hr'))) _

private lemma unitGrad_directionComplex_eq_trig {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) :
    directionComplex (unitGrad r) =
      (Real.cos (Complex.arg (slopeComplex r)) : ℂ) +
        Real.sin (Complex.arg (slopeComplex r)) * Complex.I := by
  have hn : ‖directionComplex (unitGrad r)‖ = 1 := by
    rw [directionComplex_norm, unitGrad_norm hr]
  have ha : Complex.arg (slopeComplex r) = Complex.arg (directionComplex (unitGrad r)) :=
    arg_slopeComplex_eq_arg_normalDir hr
  have hne : directionComplex (unitGrad r) ≠ 0 := by
    intro h
    have := congrArg (fun z : ℂ => ‖z‖) h
    rw [hn] at this
    norm_num at this
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero]
    rw [ha, Complex.cos_arg hne, hn, div_one]
    ring
  · simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, add_zero]
    rw [ha, Complex.sin_arg, hn, div_one]
    ring

private lemma unitGrad_eq_trig {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) :
    unitGrad r = !₂[Real.cos (Complex.arg (slopeComplex r)),
      Real.sin (Complex.arg (slopeComplex r))] := by
  rw [Convex.eq_iff]
  constructor
  · have h := congrArg Complex.re (unitGrad_directionComplex_eq_trig hr)
    simpa [directionComplex, Complex.cos_ofReal_re] using h
  · have h := congrArg Complex.im (unitGrad_directionComplex_eq_trig hr)
    simpa [directionComplex, Complex.sin_ofReal_re] using h

private lemma slopeComplex_ne_zero {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) : slopeComplex r ≠ 0 := by
  rw [slopeComplex_eq_norm_mul_directionComplex hr]
  apply mul_ne_zero
  · have hr' : Convex.IsSupporting μ.1 r := hr
    exact Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.2 (Convex.grad_ne_zero (Convex.IsSupporting.ne_zero hr')))
  · intro h
    have := congrArg (fun z : ℂ => ‖z‖) h
    rw [directionComplex_norm, unitGrad_norm hr] at this
    norm_num at this

private lemma slopeCCW_of_arg_order {μ : PlaneNorm} {a r b : Plane →L[ℝ] ℝ}
    (ha : IsSupporting μ a) (hr : IsSupporting μ r) (hb : IsSupporting μ b)
    {α θ β : ℝ} (hα : Complex.arg (slopeComplex a) = α)
    (hθ : Complex.arg (slopeComplex r) = θ) (hβ : Complex.arg (slopeComplex b) = β)
    (horder : (α < θ ∧ θ < β) ∨ (θ < β ∧ β < α) ∨ (β < α ∧ α < θ)) :
    SlopeCCW a r b := by
  change ArgCCW (slopeComplex a) (slopeComplex r) (slopeComplex b)
  refine ⟨slopeComplex_ne_zero ha, slopeComplex_ne_zero hr,
    slopeComplex_ne_zero hb, ?_⟩
  rcases horder with h | h | h
  · exact Or.inl ⟨by simpa [hα, hθ] using h.1, by simpa [hθ, hβ] using h.2⟩
  · exact Or.inr (Or.inl ⟨by simpa [hθ, hβ] using h.1, by simpa [hβ, hα] using h.2⟩)
  · exact Or.inr (Or.inr ⟨by simpa [hβ, hα] using h.1, by simpa [hα, hθ] using h.2⟩)

private lemma trigUnit_norm (θ : ℝ) : ‖(!₂[Real.cos θ, Real.sin θ] : Plane)‖ = 1 := by
  have hs : ‖(!₂[Real.cos θ, Real.sin θ] : Plane)‖ ^ 2 = 1 := by
    rw [Convex.norm_sq_eq]
    simp
  nlinarith [norm_nonneg (!₂[Real.cos θ, Real.sin θ] : Plane)]

private lemma arg_slope_of_unitGrad_eq {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) {θ : ℝ}
    (hdir : unitGrad r = !₂[Real.cos θ, Real.sin θ])
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) : Complex.arg (slopeComplex r) = θ := by
  rw [arg_slopeComplex_eq_arg_normalDir hr, hdir]
  have heq : directionComplex (!₂[Real.cos θ, Real.sin θ] : Plane) =
      (Real.cos θ : ℂ) + Real.sin θ * Complex.I := by
    apply Complex.ext <;> simp [directionComplex, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [heq]
  simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.arg_cos_add_sin_mul_I hθ

private lemma eval_eq_one_of_tendsto {a : Plane →L[ℝ] ℝ} {p : Plane}
    {r : ℕ → Plane →L[ℝ] ℝ} (hlim : Tendsto r atTop (𝓝 a))
    (heval : ∀ n, r n p = 1) : a p = 1 := by
  have h := Convex.tendsto_apply_apply hlim (tendsto_const_nhds (x := p))
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => (heval n).symm)

private noncomputable def thetaLeft (α β : ℝ) (n : ℕ) : ℝ :=
  if α < β then α + (β - α) / ((n : ℝ) + 2)
  else if α < Real.pi then α + (Real.pi - α) / ((n : ℝ) + 2)
  else -Real.pi + (β + Real.pi) / ((n : ℝ) + 2)

private noncomputable def thetaRight (α β : ℝ) (n : ℕ) : ℝ :=
  if α < β then β - (β - α) / ((n : ℝ) + 2)
  else β - (β + Real.pi) / ((n : ℝ) + 2)

private lemma tendsto_inv_nat_add_two :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp) tendsto_natCast_atTop_atTop
  exact (tendsto_inv_atTop_zero.comp hn).congr fun n => by simp

private lemma tendsto_const_div_nat_add_two (c : ℝ) :
    Tendsto (fun n : ℕ => c / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  simpa [div_eq_mul_inv] using hc.mul tendsto_inv_nat_add_two

private lemma theta_left_tendsto (α β : ℝ) :
    Tendsto (fun n : ℕ =>
      if α < β then α + (β - α) / ((n : ℝ) + 2)
      else if α < Real.pi then α + (Real.pi - α) / ((n : ℝ) + 2)
      else -Real.pi + (β + Real.pi) / ((n : ℝ) + 2)) atTop
      (𝓝 (if α < β then α else if α < Real.pi then α else -Real.pi)) := by
  by_cases hαβ : α < β
  · simp [hαβ]
    simpa using (tendsto_const_nhds.add (tendsto_const_div_nat_add_two (β - α)))
  · by_cases hαπ : α < Real.pi
    · simp [hαβ, hαπ]
      simpa using (tendsto_const_nhds.add (tendsto_const_div_nat_add_two (Real.pi - α)))
    ·
      simp [hαβ, hαπ]
      simpa using (tendsto_const_nhds.add (tendsto_const_div_nat_add_two (β + Real.pi)))

private lemma theta_right_tendsto (α β : ℝ) :
    Tendsto (fun n : ℕ =>
      if α < β then β - (β - α) / ((n : ℝ) + 2)
      else β - (β + Real.pi) / ((n : ℝ) + 2)) atTop (𝓝 β) := by
  by_cases hαβ : α < β
  · simp [hαβ]
    simpa using (tendsto_const_nhds.sub (tendsto_const_div_nat_add_two (β - α)))
  · simp [hαβ]
    simpa using (tendsto_const_nhds.sub (tendsto_const_div_nat_add_two (β + Real.pi)))

private lemma unitDirection_tendsto {θ : ℕ → ℝ} {θ₀ : ℝ}
    (hθ : Tendsto θ atTop (𝓝 θ₀)) :
    Tendsto (fun n : ℕ => !₂[Real.cos (θ n), Real.sin (θ n)] : ℕ → Plane)
      atTop (𝓝 !₂[Real.cos θ₀, Real.sin θ₀]) := by
  have hpi : Continuous (fun x : ℝ => ![Real.cos x, Real.sin x] : ℝ → Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [Real.continuous_cos, Real.continuous_sin]
  have hc : Continuous (fun x : ℝ => !₂[Real.cos x, Real.sin x] : ℝ → Plane) := by
    change Continuous ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm ∘
      fun x => ![Real.cos x, Real.sin x])
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp hpi
  exact hc.continuousAt.tendsto.comp hθ

private lemma theta_left_mem_Ioc (α β : ℝ) (hα : α ∈ Ioc (-Real.pi) Real.pi)
    (hβ : β ∈ Ioc (-Real.pi) Real.pi) (hαβ : α ≠ β) (n : ℕ) :
    thetaLeft α β n ∈ Ioc (-Real.pi) Real.pi := by
  change (if α < β then α + (β - α) / ((n : ℝ) + 2)
      else if α < Real.pi then α + (Real.pi - α) / ((n : ℝ) + 2)
      else -Real.pi + (β + Real.pi) / ((n : ℝ) + 2)) ∈ Ioc (-Real.pi) Real.pi
  have hn : 1 < (n : ℝ) + 2 := by exact_mod_cast (show 1 < n + 2 by omega)
  by_cases h : α < β
  · simp only [ite_eq_left h]
    constructor
    · have hfrac : 0 < (β - α) / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
      linarith [hα.1]
    · have hfrac : (β - α) / ((n : ℝ) + 2) < β - α :=
        div_lt_self (by linarith) hn
      linarith [hβ.2]
  · have hβα : β < α := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hαβ)
    by_cases hαπ : α < Real.pi
    · simp only [ite_eq_right h, ite_eq_left hαπ]
      constructor
      · have hfrac : 0 < (Real.pi - α) / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
        linarith [hα.1]
      · have hfrac : (Real.pi - α) / ((n : ℝ) + 2) < Real.pi - α :=
          div_lt_self (by linarith) hn
        linarith
    · have hαeq : α = Real.pi := le_antisymm hα.2 (le_of_not_gt hαπ)
      simp only [ite_eq_right h, ite_eq_right hαπ]
      constructor
      · have hfrac : 0 < (β + Real.pi) / ((n : ℝ) + 2) := div_pos (by linarith [hβ.1]) (by linarith)
        linarith
      · have hfrac : (β + Real.pi) / ((n : ℝ) + 2) < β + Real.pi :=
          div_lt_self (by linarith [hβ.1]) hn
        linarith [hβ.2]

private lemma theta_right_mem_Ioc (α β : ℝ) (hα : α ∈ Ioc (-Real.pi) Real.pi)
    (hβ : β ∈ Ioc (-Real.pi) Real.pi) (hαβ : α ≠ β) (n : ℕ) :
    thetaRight α β n ∈ Ioc (-Real.pi) Real.pi := by
  change (if α < β then β - (β - α) / ((n : ℝ) + 2)
      else β - (β + Real.pi) / ((n : ℝ) + 2)) ∈ Ioc (-Real.pi) Real.pi
  have hn : 1 < (n : ℝ) + 2 := by exact_mod_cast (show 1 < n + 2 by omega)
  by_cases h : α < β
  · simp only [ite_eq_left h]
    constructor
    · have hfrac : (β - α) / ((n : ℝ) + 2) < β - α := div_lt_self (by linarith) hn
      linarith [hα.1]
    · have hfrac : 0 < (β - α) / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
      linarith [hβ.2]
  · have hβα : β < α := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hαβ)
    simp only [ite_eq_right h]
    constructor
    · have hfrac : (β + Real.pi) / ((n : ℝ) + 2) < β + Real.pi :=
        div_lt_self (by linarith [hβ.1]) hn
      linarith
    · have hfrac : 0 < (β + Real.pi) / ((n : ℝ) + 2) :=
        div_pos (by linarith [hβ.1]) (by linarith)
      linarith [hβ.2]

private lemma theta_left_order (α β : ℝ) (hα : α ∈ Ioc (-Real.pi) Real.pi)
    (hβ : β ∈ Ioc (-Real.pi) Real.pi) (hαβ : α ≠ β) (n : ℕ) :
    (α < thetaLeft α β n ∧ thetaLeft α β n < β) ∨
      (thetaLeft α β n < β ∧ β < α) ∨ (β < α ∧ α < thetaLeft α β n) := by
  have hd : 1 < (n : ℝ) + 2 := by exact_mod_cast (show 1 < n + 2 by omega)
  by_cases h : α < β
  · simp only [thetaLeft, ite_eq_left h]
    have hp : 0 < (β - α) / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
    have hlt : (β - α) / ((n : ℝ) + 2) < β - α := div_lt_self (by linarith) hd
    left
    constructor <;> linarith
  · have hβα : β < α := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hαβ)
    by_cases hαπ : α < Real.pi
    · simp only [thetaLeft, ite_eq_right h, ite_eq_left hαπ]
      have hp : 0 < (Real.pi - α) / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
      have hlt : (Real.pi - α) / ((n : ℝ) + 2) < Real.pi - α :=
        div_lt_self (by linarith) hd
      right
      right
      exact ⟨hβα, by linarith⟩
    · have hαeq : α = Real.pi := le_antisymm hα.2 (le_of_not_gt hαπ)
      simp only [thetaLeft, ite_eq_right h, ite_eq_right hαπ]
      have hp : 0 < (β + Real.pi) / ((n : ℝ) + 2) := div_pos (by linarith [hβ.1]) (by linarith)
      have hlt : (β + Real.pi) / ((n : ℝ) + 2) < β + Real.pi :=
        div_lt_self (by linarith [hβ.1]) hd
      right
      left
      constructor <;> linarith

private lemma theta_right_order (α β : ℝ) (hβ : β ∈ Ioc (-Real.pi) Real.pi) (hαβ : α ≠ β)
    (n : ℕ) :
    (α < thetaRight α β n ∧ thetaRight α β n < β) ∨
      (thetaRight α β n < β ∧ β < α) ∨ (β < α ∧ α < thetaRight α β n) := by
  have hd : 1 < (n : ℝ) + 2 := by exact_mod_cast (show 1 < n + 2 by omega)
  by_cases h : α < β
  · simp only [thetaRight, ite_eq_left h]
    have hp : 0 < (β - α) / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
    have hlt : (β - α) / ((n : ℝ) + 2) < β - α := div_lt_self (by linarith) hd
    left
    constructor <;> linarith
  · have hβα : β < α := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hαβ)
    simp only [thetaRight, ite_eq_right h]
    have hp : 0 < (β + Real.pi) / ((n : ℝ) + 2) := div_pos (by linarith [hβ.1]) (by linarith)
    have hlt : (β + Real.pi) / ((n : ℝ) + 2) < β + Real.pi :=
      div_lt_self (by linarith [hβ.1]) hd
    right
    left
    constructor <;> linarith

theorem endpoints_eq_one_of_arc_eval (μ : PlaneNorm) {a b : Plane →L[ℝ] ℝ}
    (ha : IsSupporting μ a) (hb : IsSupporting μ b) (hab : a ≠ b) (p : Plane)
    (hinter : ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r p = 1) :
    a p = 1 ∧ b p = 1 := by
  classical
  have haC : Convex.IsSupporting μ.1 a := ha
  have hbC : Convex.IsSupporting μ.1 b := hb
  let H : {r : Plane →L[ℝ] ℝ | Convex.IsSupporting μ.1 r} ≃ₜ
      Metric.sphere (0 : Plane) 1 := Convex.supportingHomeomorph μ.2
  let sa : {r : Plane →L[ℝ] ℝ | Convex.IsSupporting μ.1 r} := ⟨a, haC⟩
  let sb : {r : Plane →L[ℝ] ℝ | Convex.IsSupporting μ.1 r} := ⟨b, hbC⟩
  let α := Complex.arg (slopeComplex a)
  let β := Complex.arg (slopeComplex b)
  have hαmem : α ∈ Ioc (-Real.pi) Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hβmem : β ∈ Ioc (-Real.pi) Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hαβ : α ≠ β := by
    intro h
    have hunit : unitGrad a = unitGrad b := by
      calc
        unitGrad a = !₂[Real.cos α, Real.sin α] := by simpa [α] using unitGrad_eq_trig ha
        _ = !₂[Real.cos β, Real.sin β] := by rw [h]
        _ = unitGrad b := by simpa [β] using (unitGrad_eq_trig hb).symm
    have hHa : (H sa : Plane) = unitGrad a := by
      simpa [H, unitGrad] using Convex.supportingHomeomorph_apply μ.2 sa
    have hHb : (H sb : Plane) = unitGrad b := by
      simpa [H, unitGrad] using Convex.supportingHomeomorph_apply μ.2 sb
    have hH : H sa = H sb := Subtype.ext (hHa.trans (hunit.trans hHb.symm))
    exact hab (congrArg Subtype.val (H.injective hH))

  let θL : ℕ → ℝ := thetaLeft α β
  have hθL : Tendsto θL atTop
      (𝓝 (if α < β then α else if α < Real.pi then α else -Real.pi)) := by
    convert theta_left_tendsto α β using 1
    funext n
    simp [θL, thetaLeft]
  have hvL : Tendsto (fun n : ℕ => !₂[Real.cos (θL n), Real.sin (θL n)] : ℕ → Plane)
      atTop (𝓝 (unitGrad a)) := by
    have h := unitDirection_tendsto hθL
    have hlim : !₂[Real.cos (if α < β then α else if α < Real.pi then α else -Real.pi),
        Real.sin (if α < β then α else if α < Real.pi then α else -Real.pi)] = unitGrad a := by
      rw [unitGrad_eq_trig ha]
      by_cases hαβ' : α < β
      · simp [α, hαβ']
      · by_cases hαπ : α < Real.pi
        · simp [α, hαβ', hαπ]
        · have hαeq : α = Real.pi := le_antisymm hαmem.2 (le_of_not_gt hαπ)
          simp [α, hαeq, not_lt_of_ge hβmem.2]
    rw [hlim] at h
    simpa only [θL] using h
  let sL : ℕ → Metric.sphere (0 : Plane) 1 := fun n =>
    ⟨!₂[Real.cos (θL n), Real.sin (θL n)], by
      simpa [Metric.mem_sphere] using trigUnit_norm (θL n)⟩
  have hsL : Tendsto sL atTop (𝓝 (H sa)) := by
    have hraw : Tendsto (fun n => (sL n : Plane)) atTop (𝓝 (unitGrad a)) := hvL
    have hsub : Tendsto sL atTop (𝓝 (⟨unitGrad a, by
        simpa [Metric.mem_sphere] using unitGrad_norm ha⟩ : Metric.sphere (0 : Plane) 1)) :=
      (tendsto_subtype_rng).2 hraw
    have hident : (⟨unitGrad a, by
        simpa [Metric.mem_sphere] using unitGrad_norm ha⟩ : Metric.sphere (0 : Plane) 1) = H sa :=
      Subtype.ext (by
        simpa [H, unitGrad] using (Convex.supportingHomeomorph_apply μ.2 sa).symm)
    rw [hident] at hsub
    exact hsub
  let RL : ℕ → {r : Plane →L[ℝ] ℝ | Convex.IsSupporting μ.1 r} := fun n => H.symm (sL n)
  let rL : ℕ → Plane →L[ℝ] ℝ := fun n => (RL n : Plane →L[ℝ] ℝ)
  have hRL : Tendsto RL atTop (𝓝 sa) := by
    have h := H.symm.continuous.continuousAt.tendsto.comp hsL
    rw [H.symm_apply_apply] at h
    change Tendsto (H.symm ∘ sL) atTop (𝓝 sa)
    exact h
  have hrL (n : ℕ) : IsSupporting μ (rL n) := (RL n).property
  have hunitL (n : ℕ) : unitGrad (rL n) = !₂[Real.cos (θL n), Real.sin (θL n)] := by
    have hmap : (H (RL n) : Plane) = !₂[Real.cos (θL n), Real.sin (θL n)] :=
      congrArg Subtype.val (H.apply_symm_apply (sL n))
    have hform := Convex.supportingHomeomorph_apply μ.2 (RL n)
    calc
      unitGrad (rL n) = (H (RL n) : Plane) := by simpa [unitGrad] using hform.symm
      _ = !₂[Real.cos (θL n), Real.sin (θL n)] := hmap
  have hargL (n : ℕ) : Complex.arg (slopeComplex (rL n)) = θL n :=
    arg_slope_of_unitGrad_eq (hrL n) (hunitL n)
      (theta_left_mem_Ioc α β hαmem hβmem hαβ n)
  have horderL (n : ℕ) := theta_left_order α β hαmem hβmem hαβ n
  have hccwL (n : ℕ) : SlopeCCW a (rL n) b :=
    slopeCCW_of_arg_order ha (hrL n) hb rfl (hargL n) rfl (horderL n)
  have hevalL (n : ℕ) : rL n p = 1 := hinter (rL n) (hrL n) (hccwL n)
  have hfunL : Tendsto rL atTop (𝓝 a) := by
    exact (tendsto_subtype_rng).mp hRL

  let θR : ℕ → ℝ := thetaRight α β
  have hθR : Tendsto θR atTop (𝓝 β) := by
    convert theta_right_tendsto α β using 1
    funext n
    simp [θR, thetaRight]
  have hvR : Tendsto (fun n : ℕ => !₂[Real.cos (θR n), Real.sin (θR n)] : ℕ → Plane)
      atTop (𝓝 (unitGrad b)) := by
    have h := unitDirection_tendsto hθR
    have hlim : !₂[Real.cos β, Real.sin β] = unitGrad b := (unitGrad_eq_trig hb).symm
    rw [hlim] at h
    simpa only [θR] using h
  let sR : ℕ → Metric.sphere (0 : Plane) 1 := fun n =>
    ⟨!₂[Real.cos (θR n), Real.sin (θR n)], by
      simpa [Metric.mem_sphere] using trigUnit_norm (θR n)⟩
  have hsR : Tendsto sR atTop (𝓝 (H sb)) := by
    have hraw : Tendsto (fun n => (sR n : Plane)) atTop (𝓝 (unitGrad b)) := hvR
    have hsub : Tendsto sR atTop (𝓝 (⟨unitGrad b, by
        simpa [Metric.mem_sphere] using unitGrad_norm hb⟩ : Metric.sphere (0 : Plane) 1)) :=
      (tendsto_subtype_rng).2 hraw
    have hident : (⟨unitGrad b, by
        simpa [Metric.mem_sphere] using unitGrad_norm hb⟩ : Metric.sphere (0 : Plane) 1) = H sb :=
      Subtype.ext (by
        simpa [H, unitGrad] using (Convex.supportingHomeomorph_apply μ.2 sb).symm)
    rw [hident] at hsub
    exact hsub
  let RR : ℕ → {r : Plane →L[ℝ] ℝ | Convex.IsSupporting μ.1 r} := fun n => H.symm (sR n)
  let rR : ℕ → Plane →L[ℝ] ℝ := fun n => (RR n : Plane →L[ℝ] ℝ)
  have hRR : Tendsto RR atTop (𝓝 sb) := by
    have h := H.symm.continuous.continuousAt.tendsto.comp hsR
    rw [H.symm_apply_apply] at h
    change Tendsto (H.symm ∘ sR) atTop (𝓝 sb)
    exact h
  have hrR (n : ℕ) : IsSupporting μ (rR n) := (RR n).property
  have hunitR (n : ℕ) : unitGrad (rR n) = !₂[Real.cos (θR n), Real.sin (θR n)] := by
    have hmap : (H (RR n) : Plane) = !₂[Real.cos (θR n), Real.sin (θR n)] :=
      congrArg Subtype.val (H.apply_symm_apply (sR n))
    have hform := Convex.supportingHomeomorph_apply μ.2 (RR n)
    calc
      unitGrad (rR n) = (H (RR n) : Plane) := by simpa [unitGrad] using hform.symm
      _ = !₂[Real.cos (θR n), Real.sin (θR n)] := hmap
  have hargR (n : ℕ) : Complex.arg (slopeComplex (rR n)) = θR n :=
    arg_slope_of_unitGrad_eq (hrR n) (hunitR n)
      (theta_right_mem_Ioc α β hαmem hβmem hαβ n)
  have horderR (n : ℕ) := theta_right_order α β hβmem hαβ n
  have hccwR (n : ℕ) : SlopeCCW a (rR n) b :=
    slopeCCW_of_arg_order ha (hrR n) hb rfl (hargR n) rfl (horderR n)
  have hevalR (n : ℕ) : rR n p = 1 := hinter (rR n) (hrR n) (hccwR n)
  have hfunR : Tendsto rR atTop (𝓝 b) := (tendsto_subtype_rng).mp hRR
  exact ⟨eval_eq_one_of_tendsto hfunL hevalL, eval_eq_one_of_tendsto hfunR hevalR⟩

theorem unit_kernel_direction_eq_normalized_point (μ : PlaneNorm)
    {a b : Plane →L[ℝ] ℝ} {p u : Plane}
    (hab : a ≠ b) (hpμ : μ.1 p = 1) (hpa : a p = 1) (hpb : b p = 1)
    (hup : (b - a) p = 0) (hu : (b - a) u = 0) (huNorm : ‖u‖ = 1)
    (hcontact : u ∈ contactArc μ a ∪ contactArc μ b) :
    u = ‖p‖⁻¹ • p := by
  classical
  have hp0 : p ≠ 0 := by
    intro h
    rw [h] at hpμ
    simp at hpμ
  have hu0 : u ≠ 0 := by
    intro h
    rw [h] at huNorm
    norm_num at huNorm
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let L : Plane →ₗ[ℝ] ℝ := (b - a).toLinearMap
  have hLne : L ≠ 0 := by
    intro hL
    apply hba
    ext x
    have hx := congrArg (fun f : Plane →ₗ[ℝ] ℝ => f x) hL
    simpa [L] using hx
  have hkerne : LinearMap.ker L ≠ ⊤ := by
    intro hker
    exact hLne (LinearMap.ker_eq_top.1 hker)
  have hpker : p ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    simpa [L] using hup
  have hspanle : ℝ ∙ p ≤ LinearMap.ker L :=
    (Submodule.span_singleton_le_iff_mem p _).2 hpker
  have hdimlt : Module.finrank ℝ (LinearMap.ker L) < 2 := by
    simpa using (Submodule.finrank_lt hkerne)
  have hdimge : 1 ≤ Module.finrank ℝ (LinearMap.ker L) := by
    have hle := Submodule.finrank_mono hspanle
    rw [finrank_span_singleton hp0] at hle
    exact hle
  have hdim : Module.finrank ℝ (LinearMap.ker L) = 1 := by omega
  have hspan : ℝ ∙ p = LinearMap.ker L :=
    Submodule.eq_of_le_of_finrank_eq hspanle (by rw [finrank_span_singleton hp0, hdim])
  have huker : u ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    simpa [L] using hu
  rw [← hspan] at huker
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 huker
  have hau : a u = c := by
    rw [← hc, map_smul, smul_eq_mul, hpa, mul_one]
  have hμu : 0 < μ.1 u := Convex.pos_of_ne_zero μ.2 hu0
  have hcpos : 0 < c := by
    rcases hcontact with hA | hB
    · rw [hA.2] at hμu
      simpa [hau] using hμu
    · have hbu : b u = c := by rw [← hc, map_smul, smul_eq_mul, hpb, mul_one]
      rw [hB.2] at hμu
      simpa [hbu] using hμu
  have hpnorm : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hmul : c * ‖p‖ = 1 := by
    have hnorm := congrArg norm hc.symm
    rw [huNorm, norm_smul, Real.norm_of_nonneg hcpos.le] at hnorm
    exact hnorm.symm
  have hcEq : c = ‖p‖⁻¹ := by
    calc
      c = c * (‖p‖ * ‖p‖⁻¹) := by rw [mul_inv_cancel₀ hpnorm.ne', mul_one]
      _ = (c * ‖p‖) * ‖p‖⁻¹ := by ring
      _ = ‖p‖⁻¹ := by rw [hmul]; simp
  calc
    u = c • p := hc.symm
    _ = ‖p‖⁻¹ • p := by rw [hcEq]

end AhlbergHoffman.A2.PartB
