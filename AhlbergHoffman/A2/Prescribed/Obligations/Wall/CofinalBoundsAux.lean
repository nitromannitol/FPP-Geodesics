/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.Secant

/-!
# Helpers for the cofinal bounds

Deterministic core of `ae_cofinal_bounds` (Part II, Section 3.2 and (3.4)): on a sample where the radial
limit (Part II, (3.3)) and the box shape along sample-dependent sequences (Part II, (2.3)) hold, the upper
half of (3.4) follows from the secant bounds and the triangle inequality at the site
`p_n = x_n - ⌊A R_n u⌉`. The lower half is the upper half with the roles of `x` and `y` exchanged.

* `cofinalAux_upper_of_all`: the upper bound when all scales are at least one and all sizes are `O(R_n)`;
* `cofinalAux_upper`: the same with the size bounds only eventual (shifting the index);
* `cofinalAux_bound_y`: the size bound for `y_n` from the one for `x_n` and `(y_n - x_n) / R_n → v`.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

theorem cofinalAux_toPlane_sub (a b : ℤ × ℤ) : toPlane (a - b) = toPlane a - toPlane b := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem cofinalAux_exists_round (t : Plane) : ∃ p : ℤ × ℤ, ‖toPlane p - t‖ ≤ 1 := by
  refine ⟨(round (t 0), round (t 1)), ?_⟩
  have h0 : |(round (t 0) : ℝ) - t 0| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round (t 0)
  have h1 : |(round (t 1) : ℝ) - t 1| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round (t 1)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have e0 : (toPlane (round (t 0), round (t 1)) - t) 0 = (round (t 0) : ℝ) - t 0 := by
    simp [toPlane]
  have e1 : (toPlane (round (t 0), round (t 1)) - t) 1 = (round (t 1) : ℝ) - t 1 := by
    simp [toPlane]
  rw [e0, e1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have a0 := sq_le_sq' (by linarith [abs_le.1 h0]) (abs_le.1 h0).2
  have a1 := sq_le_sq' (by linarith [abs_le.1 h1]) (abs_le.1 h1).2
  calc Real.sqrt (((round (t 0) : ℝ) - t 0) ^ 2 + ((round (t 1) : ℝ) - t 1) ^ 2)
      ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
    _ = 1 := Real.sqrt_one

theorem cofinalAux_bound_y (R : ℕ → ℝ) (x y : ℕ → ℤ × ℤ) (v : Plane) (C : ℝ)
    (hR : Tendsto R atTop atTop) (hC : ∀ n, ‖toPlane (x n)‖ ≤ C * R n)
    (hv : Tendsto (fun n => (R n)⁻¹ • (toPlane (y n) - toPlane (x n))) atTop (𝓝 v)) :
    ∀ᶠ n in atTop, ‖toPlane (y n)‖ ≤ (C + ‖v‖ + 1) * R n := by
  have h1 : ∀ᶠ n in atTop,
      ‖(R n)⁻¹ • (toPlane (y n) - toPlane (x n))‖ < ‖v‖ + 1 :=
    hv.norm.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [h1, hR.eventually_gt_atTop 0] with n hn hRn
  have h2 : ‖toPlane (y n) - toPlane (x n)‖ ≤ (‖v‖ + 1) * R n := by
    have e : ‖toPlane (y n) - toPlane (x n)‖
        = R n * ‖(R n)⁻¹ • (toPlane (y n) - toPlane (x n))‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hRn.le]
      field_simp
    rw [e]
    nlinarith
  calc ‖toPlane (y n)‖
      = ‖(toPlane (y n) - toPlane (x n)) + toPlane (x n)‖ := by rw [sub_add_cancel]
    _ ≤ ‖toPlane (y n) - toPlane (x n)‖ + ‖toPlane (x n)‖ := norm_add_le _ _
    _ ≤ (‖v‖ + 1) * R n + C * R n := add_le_add h2 (hC n)
    _ = (C + ‖v‖ + 1) * R n := by ring

/-- The upper half of Part II, (3.4) for scales at least one and sizes `O(R_n)` at every index, on a
sample where the radial limit and the box shape hold along sample-dependent sequences. -/
theorem cofinalAux_upper_of_all (μ : PlaneNorm) (ω : Config)
    (hRad : ∀ u : Plane, ‖u‖ = 1 → ∀ (R : ℕ → ℝ) (x p z : ℕ → ℤ × ℤ), Tendsto R atTop atTop →
      (∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * R n) →
      Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop →
      Tendsto (fun n => unitDir (z n)) atTop (𝓝 u) →
      Tendsto (fun n => (R n)⁻¹ • (toPlane (x n) - toPlane (p n))) atTop (𝓝 u) →
        Tendsto (fun n => ((passageTime ω (p n) (z n) : ℝ) - passageTime ω (x n) (z n)) / R n)
          atTop (𝓝 (μ.1 u)))
    (hBox : ∀ (R : ℕ → ℝ) (C : ℝ) (a b : ℕ → ℤ × ℤ), Tendsto R atTop atTop →
      (∀ n, ‖toPlane (a n)‖ ≤ C * R n) → (∀ n, ‖toPlane (b n)‖ ≤ C * R n) →
        Tendsto (fun n => ((passageTime ω (a n) (b n) : ℝ) - μ.1 (toPlane (b n - a n))) / R n)
          atTop (𝓝 0))
    (u v : Plane) (hu : ‖u‖ = 1) (R : ℕ → ℝ) (x y z : ℕ → ℤ × ℤ) (C : ℝ)
    (hR : Tendsto R atTop atTop) (hR1 : ∀ n, 1 ≤ R n)
    (hx : ∀ n, ‖toPlane (x n)‖ ≤ C * R n) (hy : ∀ n, ‖toPlane (y n)‖ ≤ C * R n)
    (hz : Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop)
    (hzu : Tendsto (fun n => unitDir (z n)) atTop (𝓝 u))
    (hv : Tendsto (fun n => (R n)⁻¹ • (toPlane (y n) - toPlane (x n))) atTop (𝓝 v))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ r ∈ supportSet μ ((μ.1 u)⁻¹ • u),
      ((passageTime ω (x n) (z n) : ℝ) - passageTime ω (y n) (z n)) / R n ≤ r v + ε := by
  obtain ⟨-, hS2⟩ := secant_bounds μ u v hu
  obtain ⟨A₀, hA₀⟩ := hS2 (ε / 2) (by positivity)
  set A : ℝ := max A₀ 1 with hA
  have hA1 : 1 ≤ A := le_max_right _ _
  have hApos : 0 < A := by linarith
  obtain ⟨r, hrI, hr⟩ := hA₀ A hApos (le_max_left _ _)
  have hRpos : ∀ n, 0 < R n := fun n => lt_of_lt_of_le one_pos (hR1 n)
  have hRne : ∀ n, R n ≠ 0 := fun n => (hRpos n).ne'
  have hAR : Tendsto (fun n => A * R n) atTop atTop := hR.const_mul_atTop hApos
  -- the lattice sites `p n` nearest to `x n - A R n u`
  have hround : ∀ n, ∃ p : ℤ × ℤ,
      ‖toPlane p - (toPlane (x n) - (A * R n) • u)‖ ≤ 1 :=
    fun n => cofinalAux_exists_round _
  choose p hp using hround
  -- the error terms
  set e : ℕ → Plane := fun n => toPlane (p n) - (toPlane (x n) - (A * R n) • u) with he
  have hxp : ∀ n, toPlane (x n) - toPlane (p n) = (A * R n) • u - e n := by
    intro n
    simp only [he]
    abel
  have hpx : Tendsto (fun n => (A * R n)⁻¹ • (toPlane (x n) - toPlane (p n))) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (tendsto_inv_atTop_zero.comp hAR)
    have hARpos : 0 < A * R n := mul_pos hApos (hRpos n)
    have e1 : (A * R n)⁻¹ • (toPlane (x n) - toPlane (p n)) - u = -((A * R n)⁻¹ • e n) := by
      rw [hxp, smul_sub, smul_smul, inv_mul_cancel₀ hARpos.ne', one_smul]
      abel
    rw [e1, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hARpos.le]
    calc (A * R n)⁻¹ * ‖e n‖ ≤ (A * R n)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (hp n) (inv_nonneg.2 hARpos.le)
      _ = (A * R n)⁻¹ := mul_one _
  -- the radial limit at the scale `A R_n`
  have hxA : ∃ C' : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C' * (A * R n) := by
    refine ⟨C / A, fun n => ?_⟩
    have : C / A * (A * R n) = C * R n := by field_simp
    rw [this]
    exact hx n
  have hzA : Tendsto (fun n => ‖toPlane (z n)‖ / (A * R n)) atTop atTop := by
    refine (hz.atTop_div_const hApos).congr (fun n => ?_)
    have := hRne n
    field_simp
  have hrad := hRad u hu (fun n => A * R n) x p z hAR hxA hzA hzu hpx
  have h1 : Tendsto (fun n => ((passageTime ω (p n) (z n) : ℝ) - passageTime ω (x n) (z n)) / R n)
      atTop (𝓝 (A * μ.1 u)) := by
    refine (hrad.const_mul A).congr (fun n => ?_)
    have := hRne n
    have := hApos.ne'
    field_simp
  -- the box shape for `p n` and `y n`
  have hpC : ∀ n, ‖toPlane (p n)‖ ≤ (|C| + A + 1) * R n := by
    intro n
    have hp1 : toPlane (p n) = e n + (toPlane (x n) - (A * R n) • u) := by
      simp only [he]
      abel
    have h3 : ‖toPlane (p n)‖ ≤ ‖e n‖ + (‖toPlane (x n)‖ + A * R n) := by
      rw [hp1]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (mul_pos hApos (hRpos n)).le]
    have h4 := hx n
    have h5 := hp n
    have h6 := hR1 n
    have h7 : C * R n ≤ |C| * R n := mul_le_mul_of_nonneg_right (le_abs_self C) (hRpos n).le
    nlinarith
  have hyC : ∀ n, ‖toPlane (y n)‖ ≤ (|C| + A + 1) * R n := by
    intro n
    have h4 := hy n
    have h6 := hR1 n
    have h7 : C * R n ≤ |C| * R n := mul_le_mul_of_nonneg_right (le_abs_self C) (hRpos n).le
    nlinarith [mul_le_mul_of_nonneg_right hA1 (hRpos n).le]
  have hbox := hBox R (|C| + A + 1) p y hR hpC hyC
  -- `R_n⁻¹ (y_n - p_n) → A u + v`
  have hw : Tendsto (fun n => (R n)⁻¹ • toPlane (y n - p n)) atTop (𝓝 (A • u + v)) := by
    refine ((hpx.const_smul A).add hv).congr (fun n => ?_)
    rw [cofinalAux_toPlane_sub, smul_smul, show A * (A * R n)⁻¹ = (R n)⁻¹ by
      have := hRne n
      have := hApos.ne'
      field_simp, ← smul_add]
    congr 1
    abel
  have hmu : Tendsto (fun n => μ.1 (toPlane (y n - p n)) / R n) atTop (𝓝 (μ.1 (A • u + v))) := by
    refine (((Convex.continuous_seminorm μ.1).tendsto _).comp hw).congr (fun n => ?_)
    simp only [Function.comp, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 (hRpos n).le)]
    rw [inv_mul_eq_div]
  have h2 : Tendsto (fun n => (passageTime ω (p n) (y n) : ℝ) / R n) atTop
      (𝓝 (μ.1 (A • u + v))) := by
    have := hbox.add hmu
    rw [zero_add] at this
    refine this.congr (fun n => ?_)
    ring
  -- assemble
  have h3 : Tendsto (fun n => (passageTime ω (p n) (y n) : ℝ) / R n
      - ((passageTime ω (p n) (z n) : ℝ) - passageTime ω (x n) (z n)) / R n) atTop
      (𝓝 (μ.1 (A • u + v) - A * μ.1 u)) := h2.sub h1
  have h4 : μ.1 (A • u + v) - A * μ.1 u < r v + ε := by linarith
  filter_upwards [h3.eventually (Iio_mem_nhds h4)] with n hn
  refine ⟨r, hrI, le_of_lt (lt_of_le_of_lt ?_ hn)⟩
  have htri : (passageTime ω (p n) (z n) : ℝ)
      ≤ passageTime ω (p n) (y n) + passageTime ω (y n) (z n) := by
    exact_mod_cast Shape.passageTime_triangle ω (p n) (y n) (z n)
  rw [← sub_div]
  refine div_le_div_of_nonneg_right ?_ (hRpos n).le
  linarith

/-- The upper half of Part II, (3.4) with the size bounds only for large `n`. -/
theorem cofinalAux_upper (μ : PlaneNorm) (ω : Config)
    (hRad : ∀ u : Plane, ‖u‖ = 1 → ∀ (R : ℕ → ℝ) (x p z : ℕ → ℤ × ℤ), Tendsto R atTop atTop →
      (∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * R n) →
      Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop →
      Tendsto (fun n => unitDir (z n)) atTop (𝓝 u) →
      Tendsto (fun n => (R n)⁻¹ • (toPlane (x n) - toPlane (p n))) atTop (𝓝 u) →
        Tendsto (fun n => ((passageTime ω (p n) (z n) : ℝ) - passageTime ω (x n) (z n)) / R n)
          atTop (𝓝 (μ.1 u)))
    (hBox : ∀ (R : ℕ → ℝ) (C : ℝ) (a b : ℕ → ℤ × ℤ), Tendsto R atTop atTop →
      (∀ n, ‖toPlane (a n)‖ ≤ C * R n) → (∀ n, ‖toPlane (b n)‖ ≤ C * R n) →
        Tendsto (fun n => ((passageTime ω (a n) (b n) : ℝ) - μ.1 (toPlane (b n - a n))) / R n)
          atTop (𝓝 0))
    (u v : Plane) (hu : ‖u‖ = 1) (R : ℕ → ℝ) (x y z : ℕ → ℤ × ℤ) (C₁ C₂ : ℝ)
    (hR : Tendsto R atTop atTop)
    (hx : ∀ᶠ n in atTop, ‖toPlane (x n)‖ ≤ C₁ * R n)
    (hy : ∀ᶠ n in atTop, ‖toPlane (y n)‖ ≤ C₂ * R n)
    (hz : Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop)
    (hzu : Tendsto (fun n => unitDir (z n)) atTop (𝓝 u))
    (hv : Tendsto (fun n => (R n)⁻¹ • (toPlane (y n) - toPlane (x n))) atTop (𝓝 v))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ r ∈ supportSet μ ((μ.1 u)⁻¹ • u),
      ((passageTime ω (x n) (z n) : ℝ) - passageTime ω (y n) (z n)) / R n ≤ r v + ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.and (hy.and (hR.eventually_ge_atTop 1)))
  have hsh := tendsto_add_atTop_nat N
  have h := cofinalAux_upper_of_all μ ω hRad hBox u v hu (fun n => R (n + N))
    (fun n => x (n + N)) (fun n => y (n + N)) (fun n => z (n + N)) (max C₁ C₂)
    (hR.comp hsh) (fun n => (hN _ (by omega)).2.2)
    (fun n => ((hN (n + N) (by omega)).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (zero_le_one.trans (hN (n + N) (by omega)).2.2)))
    (fun n => ((hN (n + N) (by omega)).2.1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (zero_le_one.trans (hN (n + N) (by omega)).2.2)))
    (hz.comp hsh) (hzu.comp hsh) (hv.comp hsh) ε hε
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨a + N, fun n hn => ?_⟩
  have hnN : n - N + N = n := by omega
  simpa only [hnN] using ha (n - N) (by omega)

end AhlbergHoffman.A2.Prescribed
