/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Arc
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Norm
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Trig
/-!
# The two boundary arcs of the cycle

The inner arc runs clockwise on `∂K_n` from the exit `p_U` of `U` to the point `w_n` of the west
staircase; the outer arc runs clockwise on `∂K_S` from the west staircase to the point `u_S` of `U`.
All angles are taken in the rotated frame `z ↦ w * cc z`.
-/
@[expose] public section
open Complex Real
namespace AhlbergHoffman.A2.PartB.Late
open AhlbergHoffman AhlbergHoffman.Planar

/-- The angle of a lattice point in the rotated frame. -/
noncomputable def psi (w : ℂ) (z : ℤ × ℤ) : ℝ := (w * cc z).arg

theorem box_of_nrm {r : ℤ} {z : ℤ × ℤ} (h : nrm z = r) : InClosedBox r z ∧ ¬ InBox r z := by
  unfold nrm at h
  simp only [abs_eq_max_neg] at h
  unfold InClosedBox InBox
  omega

theorem nrm_of_box {r : ℤ} {z : ℤ × ℤ} (h1 : InClosedBox r z) (h2 : ¬ InBox r z) : nrm z = r := by
  unfold nrm
  simp only [abs_eq_max_neg]
  unfold InClosedBox at h1
  unfold InBox at h2
  omega

theorem sqPt_nrm {r : ℤ} (hr : 0 < r) (s : ℤ) : nrm (sqPt r s) = r :=
  nrm_of_box (sqPt_mem hr s).1 (sqPt_mem hr s).2

theorem inner_arc {w : ℂ} (hw : w ≠ 0) {n : ℤ} (hn : 0 < n) {pU wn pL P : ℤ × ℤ}
    (hpU : nrm pU = n) (hwn : nrm wn = n) (hpL : nrm pL = n) (hP : nrm P = n)
    (hU : -(π / 12) < psi w pU ∧ psi w pU < π / 12)
    (hL : psi w pU < psi w pL ∧ psi w pL < π / 12)
    (hW : 3 * π / 4 < |psi w wn|)
    (hPa : -(3 * π / 4) ≤ psi w P ∧ psi w P ≤ -(π / 4)) :
    ∃ s₀ : ℤ, ∃ L₁ : ℕ, 0 < L₁ ∧ (L₁ : ℤ) < 8 * n ∧ sqPt n s₀ = pU ∧ sqPt n (s₀ + L₁) = wn ∧
      (∀ i : ℕ, i ≤ L₁ → sqPt n (s₀ + i) ≠ pL) ∧ ∃ i : ℕ, i < L₁ ∧ sqPt n (s₀ + i) = P := by
  have hp := Real.pi_pos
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
    linarith only [h2, hk', hψb, hU.2, hp, mul_le_mul_of_nonneg_left h' hp.le]
  have k1 : k ≤ 1 := by
    by_contra hneg
    have : 2 ≤ k := by omega
    have h' : (2 : ℝ) ≤ k := by exact_mod_cast this
    linarith only [h1, hk', hψb', hU.1, hp, mul_le_mul_of_nonneg_left h' hp.le]
  -- the lifted angle of `wn`
  have hφw : -(5 * π / 4) < sqAng n sw + w.arg ∧ sqAng n sw + w.arg < -(3 * π / 4) := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp at hk'
      rcases lt_abs.mp hW with h | h
      · linarith only [hk', h, h2, hU.2, hp]
      · constructor <;> linarith only [hk', h, hψb, hp]
    · simp at hk'
      rcases lt_abs.mp hW with h | h
      · constructor <;> linarith only [hk', h, hψb']
      · linarith only [hk', h, h1, hU.1, hp]
  have hlt : s₀ < sw := by
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with h | h
    · have := sqAng_anti hn h; linarith only [this, hφ₀', hφw.2, hU.1, hp]
    · subst h; linarith only [hφ₀', hφw.2, hU.1, hp]
  have hlt8 : sw < s₀ + 8 * n := by
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with h | h
    · have := sqAng_anti hn h
      rw [show s₀ + 8 * n = s₀ + 8 * n * 1 by ring, sqAng_add_period_int hn] at this
      push_cast at this; linarith only [this, h1, hφ₀']
    · rw [← h, show s₀ + 8 * n = s₀ + 8 * n * 1 by ring, sqAng_add_period_int hn] at h1
      push_cast at h1; linarith only [h1, hφ₀']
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
      linarith only [hm', hmono1, hφ₀', hL.1, hp, mul_le_mul_of_nonneg_left h' hp.le]
    have m1 : m < 1 := by
      by_contra hneg
      have : 1 ≤ m := by omega
      have h' : (1 : ℝ) ≤ m := by exact_mod_cast this
      linarith only [hm', hmono2, hφw.1, hL.2, hp, mul_le_mul_of_nonneg_left h' hp.le]
    omega
  · obtain ⟨se, hse, h1', h2'⟩ := exists_param_near hn hw (box_of_nrm hP).1 (box_of_nrm hP).2 X
    obtain ⟨j, hj⟩ := psi_sqPt hn hw se
    rw [hse] at hj
    have hj' : psi w P = sqAng n se + w.arg + 2 * π * j := hj
    have j0 : 0 ≤ j := by
      by_contra hneg
      have : j ≤ -1 := by omega
      have h' : (j : ℝ) ≤ -1 := by exact_mod_cast this
      linarith only [hj', h2', hU.2, hPa.1, hp, mul_le_mul_of_nonneg_left h' hp.le]
    have j1 : j < 1 := by
      by_contra hneg
      have : 1 ≤ j := by omega
      have h' : (1 : ℝ) ≤ j := by exact_mod_cast this
      linarith only [hj', h1', hU.1, hPa.2, hp, mul_le_mul_of_nonneg_left h' hp.le]
    have hj0 : j = 0 := by omega
    subst hj0
    simp at hj'
    have hse0 : s₀ < se := by
      by_contra hge
      push Not at hge
      rcases hge.lt_or_eq with h | h
      · have := sqAng_anti hn h; linarith only [this, hφ₀', hj', hU.1, hPa.2, hp]
      · subst h; linarith only [hφ₀', hj', hU.1, hPa.2, hp]
    have hsew : se < sw := by
      by_contra hge
      push Not at hge
      rcases hge.lt_or_eq with h | h
      · have := sqAng_anti hn h; linarith only [this, hj', hφw.2, hPa.1]
      · subst h; linarith only [hj', hφw.2, hPa.1]
    exact ⟨(se - s₀).toNat, by omega, by rw [show s₀ + ((se - s₀).toNat : ℤ) = se by omega, hse]⟩

theorem outer_arc {w : ℂ} (hw : w ≠ 0) {S : ℤ} (hS : 0 < S) {wS uS : ℤ × ℤ}
    (hwS : nrm wS = S) (huS : nrm uS = S) (hW : 3 * π / 4 < |psi w wS|)
    (hU : -(π / 12) < psi w uS ∧ psi w uS < π / 2 + π / 12) :
    ∃ s₁ : ℤ, ∃ L₃ : ℕ, (L₃ : ℤ) < 8 * S ∧ sqPt S s₁ = wS ∧ sqPt S (s₁ + L₃) = uS ∧
      ∀ i : ℕ, i ≤ L₃ → ¬ ((w * cc (sqPt S (s₁ + i))).im ≤ -|(w * cc (sqPt S (s₁ + i))).re|) := by
  have hp := Real.pi_pos
  obtain ⟨s₁, hs₁, h1, h2⟩ := exists_param_near hS hw (box_of_nrm hwS).1 (box_of_nrm hwS).2
    (5 * π / 4)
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
    linarith only [h2, hk', hψb, hp, mul_le_mul_of_nonneg_left h' hp.le]
  have k1 : k ≤ 0 := by
    by_contra hneg
    have : 1 ≤ k := by omega
    have h' : (1 : ℝ) ≤ k := by exact_mod_cast this
    linarith only [h1, hk', hψb', hp, mul_le_mul_of_nonneg_left h' hp.le]
  have hφ1 : 3 * π / 4 < sqAng S s₁ + w.arg ∧ sqAng S s₁ + w.arg < 5 * π / 4 := by
    rcases (by omega : k = 0 ∨ k = -1) with rfl | rfl
    · simp at hk'
      rcases lt_abs.mp hW with h | h
      · constructor <;> linarith only [hk', h, hψb', hp]
      · linarith only [hk', h, h1]
    · simp at hk'
      rcases lt_abs.mp hW with h | h
      · linarith only [hk', h, h2, hp]
      · constructor <;> linarith only [hk', h, hψb, hp]
  obtain ⟨s₂, hs₂, h3, h4⟩ := exists_param_near hS hw (box_of_nrm huS).1 (box_of_nrm huS).2
    (sqAng S s₁ + w.arg)
  obtain ⟨j, hj⟩ := psi_sqPt hS hw s₂
  rw [hs₂] at hj
  have hj' : psi w uS = sqAng S s₂ + w.arg + 2 * π * j := hj
  have j0 : 0 ≤ j := by
    by_contra hneg
    have : j ≤ -1 := by omega
    have h' : (j : ℝ) ≤ -1 := by exact_mod_cast this
    linarith only [hj', h4, hφ1.2, hU.1, hp, mul_le_mul_of_nonneg_left h' hp.le]
  have j1 : j < 1 := by
    by_contra hneg
    have : 1 ≤ j := by omega
    have h' : (1 : ℝ) ≤ j := by exact_mod_cast this
    linarith only [hj', h3, hφ1.1, hU.2, hp, mul_le_mul_of_nonneg_left h' hp.le]
  have hj0 : j = 0 := by omega
  subst hj0
  simp at hj'
  have hle : s₁ ≤ s₂ := by
    by_contra hgt
    push Not at hgt
    have := sqAng_anti hS hgt
    linarith only [this, h4]
  have hlt8 : s₂ < s₁ + 8 * S := by
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with h | h
    · have := sqAng_anti hS h
      rw [show s₁ + 8 * S = s₁ + 8 * S * 1 by ring, sqAng_add_period_int hS] at this
      push_cast at this; linarith only [this, h3]
    · rw [← h, show s₁ + 8 * S = s₁ + 8 * S * 1 by ring, sqAng_add_period_int hS] at h3
      push_cast at h3; linarith only [h3]
  obtain ⟨L₃, hL₃⟩ : ∃ L₃ : ℕ, (L₃ : ℤ) = s₂ - s₁ := ⟨(s₂ - s₁).toNat, by omega⟩
  refine ⟨s₁, L₃, by omega, hs₁, by rw [show s₁ + L₃ = s₂ by omega, hs₂], ?_⟩
  intro i hi hcone
  have hz : w * cc (sqPt S (s₁ + i)) ≠ 0 :=
    mul_ne_zero hw (cc_ne_zero_of_closedBox hS (sqPt_mem hS _).2)
  have hang := arg_mem_south_cone hz hcone
  obtain ⟨m, hm⟩ := psi_sqPt hS hw (s₁ + i)
  have hm' : (w * cc (sqPt S (s₁ + i))).arg = sqAng S (s₁ + i) + w.arg + 2 * π * m := hm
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
    linarith only [hm', hmono2, hj', hU.1, hang.2, hp, mul_le_mul_of_nonneg_left h' hp.le]
  have m1 : -1 < m := by
    by_contra hneg
    have : m ≤ -1 := by omega
    have h' : (m : ℝ) ≤ -1 := by exact_mod_cast this
    linarith only [hm', hmono1, hφ1.2, hang.1, hp, mul_le_mul_of_nonneg_left h' hp.le]
  omega

end AhlbergHoffman.A2.PartB.Late
