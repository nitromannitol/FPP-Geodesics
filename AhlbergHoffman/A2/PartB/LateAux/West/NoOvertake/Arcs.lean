/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.ArcLemmas
/-!
# The two boundary arcs of the cycle, with general angle windows

The inner arc runs clockwise on `∂K_n` from the exit `p_U` of `U` to the point `w_n` of the west
ray; the outer arc runs clockwise on `∂K_S` from the west ray to the point `u_S` of `U`. Angles are
taken in the rotated frame `z ↦ w * cc z`, where west is the cut `±π`: the west ray has `|ψ| > π - e₁`,
the rays `U`, `L` have `|ψ| ≤ π - e₂` with `e₁ < e₂`, and `U` has `ψ > α`.
-/
@[expose] public section
open Complex Real
namespace AhlbergHoffman.A2.PartB.Late
open AhlbergHoffman AhlbergHoffman.Planar

theorem inner_arc' {w : ℂ} (hw : w ≠ 0) {n : ℤ} (hn : 0 < n) {e₁ e₂ α : ℝ} (h12 : e₁ < e₂)
    {pU wn pL P : ℤ × ℤ}
    (hpU : nrm pU = n) (hwn : nrm wn = n) (hpL : nrm pL = n) (hP : nrm P = n)
    (hU : α < psi w pU ∧ psi w pU ≤ π - e₂)
    (hL : psi w pU < psi w pL ∧ psi w pL ≤ π - e₂)
    (hW : π - e₁ < |psi w wn|)
    (hPa : -π + e₂ ≤ psi w P ∧ psi w P ≤ α) :
    ∃ s₀ : ℤ, ∃ L₁ : ℕ, 0 < L₁ ∧ (L₁ : ℤ) < 8 * n ∧ sqPt n s₀ = pU ∧ sqPt n (s₀ + L₁) = wn ∧
      (∀ i : ℕ, i ≤ L₁ → sqPt n (s₀ + i) ≠ pL) ∧ ∃ i : ℕ, i < L₁ ∧ sqPt n (s₀ + i) = P := by
  have hp := Real.pi_pos
  have hα : -π + e₂ ≤ α := by linarith [hPa.1, hPa.2]
  have he1 : 0 < e₁ := by
    have := Complex.abs_arg_le_pi (w * cc wn)
    change |psi w wn| ≤ π at this
    linarith
  obtain ⟨s₀, hs₀, hφ₀⟩ := exists_param_psi hn hw (box_of_nrm hpU).1 (box_of_nrm hpU).2
  set X := psi w pU with hX
  have hφ₀' : sqAng n s₀ + w.arg = X := hφ₀
  obtain ⟨sw, hsw, h1, h2⟩ := exists_param_near hn hw (box_of_nrm hwn).1 (box_of_nrm hwn).2 X
  obtain ⟨k, hk⟩ := psi_sqPt hn hw sw
  rw [hsw] at hk
  have hk' : psi w wn = sqAng n sw + w.arg + 2 * π * k := hk
  have hψb := Complex.neg_pi_lt_arg (w * cc wn)
  have hψb' := Complex.arg_le_pi (w * cc wn)
  change -π < psi w wn at hψb
  change psi w wn ≤ π at hψb'
  have k0 : 0 ≤ k := by
    by_contra hneg
    have : k ≤ -1 := by omega
    have h' : (k : ℝ) ≤ -1 := by exact_mod_cast this
    have hh := mul_le_mul_of_nonneg_left h' hp.le
    linarith only [h12, he1, hL.1, hL.2, h2, hk', hψb, hh]
  have k1 : k ≤ 1 := by
    by_contra hneg
    have : 2 ≤ k := by omega
    have h' : (2 : ℝ) ≤ k := by exact_mod_cast this
    linarith only [h12, hPa.1, hPa.2, he1, hU.1, h1, hk', hψb', mul_nonneg hp.le (sub_nonneg.mpr h')]
  -- the lifted angle of `wn`
  have hφw : -π - e₁ < sqAng n sw + w.arg ∧ sqAng n sw + w.arg < -π + e₁ := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp at hk'
      rcases lt_abs.mp hW with h | h
      · linarith [hU.2]
      · constructor <;> linarith
    · simp at hk'
      rcases lt_abs.mp hW with h | h
      · constructor <;> linarith
      · linarith [hU.1]
  have hlt : s₀ < sw := by
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with h | h
    · have := sqAng_anti hn h; linarith [hU.1, hφw.2]
    · subst h; linarith [hU.1, hφw.2]
  have hlt8 : sw < s₀ + 8 * n := by
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with h | h
    · have := sqAng_anti hn h
      rw [show s₀ + 8 * n = s₀ + 8 * n * 1 by ring, sqAng_add_period_int hn] at this
      push_cast at this; linarith
    · rw [← h, show s₀ + 8 * n = s₀ + 8 * n * 1 by ring, sqAng_add_period_int hn] at h1
      push_cast at h1; linarith
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : ℕ, (L₁ : ℤ) = sw - s₀ := ⟨(sw - s₀).toNat, by omega⟩
  have hsL : s₀ + L₁ = sw := by omega
  refine ⟨s₀, L₁, by omega, by omega, hs₀, by rw [hsL, hsw], ?_, ?_⟩
  · intro i hi hEq
    obtain ⟨m, hm⟩ := psi_sqPt hn hw (s₀ + i)
    rw [hEq] at hm
    have hmono1 : sqAng n (s₀ + i) ≤ sqAng n s₀ := by
      rcases (by omega : (i : ℤ) = 0 ∨ 0 < (i : ℤ)) with h | h
      · rw [h]; simp
      · exact (sqAng_anti hn (by omega)).le
    have hmono2 : sqAng n sw ≤ sqAng n (s₀ + i) := by
      rcases (by omega : s₀ + i = sw ∨ s₀ + i < sw) with h | h
      · rw [h]
      · exact (sqAng_anti hn h).le
    have hm' : psi w pL = sqAng n (s₀ + i) + w.arg + 2 * π * m := hm
    have m0 : 0 < m := by
      by_contra hneg
      have : m ≤ 0 := by omega
      have h' : (m : ℝ) ≤ 0 := by exact_mod_cast this
      have hh := mul_le_mul_of_nonneg_left h' hp.le
      linarith only [hL.1, hφ₀', hmono1, hm', hh]
    have m1 : m < 1 := by
      by_contra hneg
      have : 1 ≤ m := by omega
      have h' : (1 : ℝ) ≤ m := by exact_mod_cast this
      linarith only [h12, hL.2, hφw.1, hmono2, hm', mul_nonneg hp.le (sub_nonneg.mpr h')]
    omega
  · obtain ⟨se, hse, h1', h2'⟩ := exists_param_near hn hw (box_of_nrm hP).1 (box_of_nrm hP).2 X
    obtain ⟨j, hj⟩ := psi_sqPt hn hw se
    rw [hse] at hj
    have hj' : psi w P = sqAng n se + w.arg + 2 * π * j := hj
    have j0 : 0 ≤ j := by
      by_contra hneg
      have : j ≤ -1 := by omega
      have h' : (j : ℝ) ≤ -1 := by exact_mod_cast this
      have hh := mul_le_mul_of_nonneg_left h' hp.le
      linarith only [h12, hPa.1, he1, hL.1, hL.2, h2', hj', hh]
    have j1 : j < 1 := by
      by_contra hneg
      have : 1 ≤ j := by omega
      have h' : (1 : ℝ) ≤ j := by exact_mod_cast this
      linarith only [hPa.2, hU.1, h1', hj', mul_nonneg hp.le (sub_nonneg.mpr h')]
    have hj0 : j = 0 := by omega
    subst hj0
    simp at hj'
    have hse0 : s₀ < se := by
      by_contra hge
      push Not at hge
      rcases hge.lt_or_eq with h | h
      · have := sqAng_anti hn h; linarith [hU.1, hPa.2]
      · subst h; linarith [hU.1, hPa.2]
    have hsew : se < sw := by
      by_contra hge
      push Not at hge
      rcases hge.lt_or_eq with h | h
      · have := sqAng_anti hn h; linarith [hPa.1, hφw.2]
      · subst h; linarith [hPa.1, hφw.2]
    exact ⟨(se - s₀).toNat, by omega, by rw [show s₀ + ((se - s₀).toNat : ℤ) = se by omega, hse]⟩

theorem outer_arc' {w : ℂ} (hw : w ≠ 0) {S : ℤ} (hS : 0 < S) {e₁ e₂ α : ℝ} (h12 : e₁ < e₂)
    {wS uS : ℤ × ℤ}
    (hwS : nrm wS = S) (huS : nrm uS = S) (hW : π - e₁ < |psi w wS|)
    (hU : α < psi w uS ∧ psi w uS ≤ π - e₂) (hα : -π + e₂ ≤ α) :
    ∃ s₁ : ℤ, ∃ L₃ : ℕ, (L₃ : ℤ) < 8 * S ∧ sqPt S s₁ = wS ∧ sqPt S (s₁ + L₃) = uS ∧
      ∀ i : ℕ, i ≤ L₃ → ¬ (-π + e₂ ≤ psi w (sqPt S (s₁ + i)) ∧ psi w (sqPt S (s₁ + i)) ≤ α) := by
  have hp := Real.pi_pos
  have he1 : 0 < e₁ := by
    have := Complex.abs_arg_le_pi (w * cc wS)
    change |psi w wS| ≤ π at this
    linarith
  have he2 : e₂ < π := by linarith [hU.1, hU.2]
  obtain ⟨s₁, hs₁, h1, h2⟩ := exists_param_near hS hw (box_of_nrm hwS).1 (box_of_nrm hwS).2
    (π + e₁)
  obtain ⟨k, hk⟩ := psi_sqPt hS hw s₁
  rw [hs₁] at hk
  have hk' : psi w wS = sqAng S s₁ + w.arg + 2 * π * k := hk
  have hψb := Complex.neg_pi_lt_arg (w * cc wS)
  have hψb' := Complex.arg_le_pi (w * cc wS)
  change -π < psi w wS at hψb
  change psi w wS ≤ π at hψb'
  have k0 : -1 ≤ k := by
    by_contra hneg
    have : k ≤ -2 := by omega
    have h' : (k : ℝ) ≤ -2 := by exact_mod_cast this
    have hh := mul_le_mul_of_nonneg_left h' hp.le
    linarith only [h12, he1, he2, h2, hk', hψb, hh]
  have k1 : k ≤ 0 := by
    by_contra hneg
    have : 1 ≤ k := by omega
    have h' : (1 : ℝ) ≤ k := by exact_mod_cast this
    linarith only [he1, h1, hk', hψb', mul_nonneg hp.le (sub_nonneg.mpr h')]
  have hφ1 : π - e₁ < sqAng S s₁ + w.arg ∧ sqAng S s₁ + w.arg < π + e₁ := by
    rcases (by omega : k = 0 ∨ k = -1) with rfl | rfl
    · simp at hk'
      rcases lt_abs.mp hW with h | h
      · constructor <;> linarith
      · linarith
    · simp at hk'
      rcases lt_abs.mp hW with h | h
      · linarith
      · constructor <;> linarith
  obtain ⟨s₂, hs₂, h3, h4⟩ := exists_param_near hS hw (box_of_nrm huS).1 (box_of_nrm huS).2
    (sqAng S s₁ + w.arg)
  obtain ⟨j, hj⟩ := psi_sqPt hS hw s₂
  rw [hs₂] at hj
  have hj' : psi w uS = sqAng S s₂ + w.arg + 2 * π * j := hj
  have j0 : 0 ≤ j := by
    by_contra hneg
    have : j ≤ -1 := by omega
    have h' : (j : ℝ) ≤ -1 := by exact_mod_cast this
    have hh := mul_le_mul_of_nonneg_left h' hp.le
    linarith only [h12, hU.1, hα, h2, h4, hj', hh]
  have j1 : j < 1 := by
    by_contra hneg
    have : 1 ≤ j := by omega
    have h' : (1 : ℝ) ≤ j := by exact_mod_cast this
    linarith only [h12, hU.2, hφ1.1, h3, hj', mul_nonneg hp.le (sub_nonneg.mpr h')]
  have hj0 : j = 0 := by omega
  subst hj0
  simp at hj'
  have hle : s₁ ≤ s₂ := by
    by_contra hgt
    push Not at hgt
    have := sqAng_anti hS hgt
    linarith
  have hlt8 : s₂ < s₁ + 8 * S := by
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with h | h
    · have := sqAng_anti hS h
      rw [show s₁ + 8 * S = s₁ + 8 * S * 1 by ring, sqAng_add_period_int hS] at this
      push_cast at this; linarith
    · rw [← h, show s₁ + 8 * S = s₁ + 8 * S * 1 by ring, sqAng_add_period_int hS] at h3
      push_cast at h3; linarith
  obtain ⟨L₃, hL₃⟩ : ∃ L₃ : ℕ, (L₃ : ℤ) = s₂ - s₁ := ⟨(s₂ - s₁).toNat, by omega⟩
  refine ⟨s₁, L₃, by omega, hs₁, by rw [show s₁ + L₃ = s₂ by omega, hs₂], ?_⟩
  intro i hi ⟨hc1, hc2⟩
  obtain ⟨m, hm⟩ := psi_sqPt hS hw (s₁ + i)
  have hm' : psi w (sqPt S (s₁ + i)) = sqAng S (s₁ + i) + w.arg + 2 * π * m := hm
  have hmono1 : sqAng S (s₁ + i) ≤ sqAng S s₁ := by
    rcases (by omega : (i : ℤ) = 0 ∨ 0 < (i : ℤ)) with h | h
    · rw [h]; simp
    · exact (sqAng_anti hS (by omega)).le
  have hmono2 : sqAng S s₂ ≤ sqAng S (s₁ + i) := by
    rcases (by omega : s₁ + i = s₂ ∨ s₁ + i < s₂) with h | h
    · rw [h]
    · exact (sqAng_anti hS h).le
  have m0 : m < 0 := by
    by_contra hneg
    have : 0 ≤ m := by omega
    have h' : (0 : ℝ) ≤ m := by exact_mod_cast this
    linarith only [hU.1, hj', hc2, hm', hmono2, mul_nonneg hp.le h']
  have m1 : -1 < m := by
    by_contra hneg
    have : m ≤ -1 := by omega
    have h' : (m : ℝ) ≤ -1 := by exact_mod_cast this
    have hh := mul_le_mul_of_nonneg_left h' hp.le
    linarith only [h12, h2, hc1, hm', hmono1, hh]
  omega

end AhlbergHoffman.A2.PartB.Late
