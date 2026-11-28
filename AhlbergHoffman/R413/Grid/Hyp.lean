/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Grid.Chain

/-!
# The grid event gives multiscale chains

* the meshes: `l_{j+1} ∣ l_j ≤ 16 l_{j+1}`, `l_{jm} = 1` for `jm = ⌊(m + 2)/4⌋`,
  `L ≤ 2^{4j+1} l_j`, and the square sides `V_j` decrease;
* `GP.chainHyp`: on the grid event with small holes, every choice of usable vertices on columns
  near a common transverse target satisfies the hypotheses of the multiscale chain, with cell
  excess `ex_j`, longitudinal slack `l_J + 10 V_J` and transverse slack `23 V_J`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

namespace GP

variable {G : GP}

theorem l_pos (j : ℕ) : 0 < G.l j := by unfold l; positivity

theorem l_dvd_succ (j : ℕ) : (G.l (j + 1) : ℤ) ∣ G.l j := by
  unfold l
  exact Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow 2 (by omega))

theorem l_le_succ (j : ℕ) : G.l j ≤ 16 * G.l (j + 1) := by
  unfold l
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem l_jm : G.l ((G.m + 2) / 4) = 1 := by
  unfold l
  rw [show G.m - 4 * ((G.m + 2) / 4) - 1 = 0 by omega, pow_zero]

theorem l_anti {J j : ℕ} (h : J ≤ j) : G.l j ≤ G.l J := by
  unfold l; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem two_pow_m_le (j : ℕ) : 2 ^ G.m ≤ 2 ^ (4 * j + 1) * G.l j := by
  unfold l; rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem w_succ {j : ℕ} (h : j < G.k) : G.w j = 2 * G.w (j + 1) := by
  unfold w
  rw [show G.k - j = (G.k - (j + 1)) + 1 by omega, pow_succ]; ring

theorem V_succ_le {j : ℕ} (hj : 1 ≤ j) (hk : j < G.k) : G.V (j + 1) ≤ G.V j := by
  unfold V T
  rw [w_succ hk]
  have : G.cq * (j + 1) = G.cq * j + G.cq := by ring
  rw [this]
  have : G.cq ≤ G.cq * j := Nat.le_mul_of_pos_right _ hj
  nlinarith

theorem V_anti {J : ℕ} (hJ : 1 ≤ J) : ∀ n j, j = J + n → j ≤ G.k → G.V j ≤ G.V J := by
  intro n
  induction n with
  | zero => intro j hj _; rw [hj]; rfl
  | succ n ih =>
    intro j hj hk
    rw [hj, ← add_assoc]
    exact (V_succ_le (by omega) (by omega)).trans (ih (J + n) rfl (by omega))

theorem ex_nonneg (hK : 0 ≤ G.Kc) (j : ℕ) : 0 ≤ G.ex j := by
  unfold ex; positivity

/-- **The grid event gives the hypotheses of the multiscale chain.** -/
theorem chainHyp (hb : |G.b| ≤ 1) (hK : 0 ≤ G.Kc) (hm : 0 ≤ G.m₀) {J : ℕ} (hJ1 : 1 ≤ J)
    (hcq : 1 ≤ G.cq) (hk : (G.m + 2) / 4 < G.k)
    (hw : ∀ j, J ≤ j → j ≤ (G.m + 2) / 4 → 6 * G.h₀ + 4 ≤ G.w j)
    {A R : ℝ} {ω : Config} (hgrid : G.gridGood J A R ω) {XB RB : ℝ}
    (hsm : ∀ y : ℤ × ℤ, |(y.1 : ℝ)| ≤ XB → |rc G.b y| ≤ RB → SmallAt (badSet G.M ω) G.h₀ y)
    {r₀ : ℝ} (hr₀ : |r₀| ≤ R * 2 ^ G.k) (hR : 0 ≤ R) {ξmin ξmax : ℤ}
    (hξ : ∀ ξ, ξmin ≤ ξ → ξ ≤ ξmax → |(ξ : ℝ)| ≤ (⌈A⌉₊ + 4) * 2 ^ G.m)
    (hXB : ((⌈A⌉₊ : ℝ) + 4) * 2 ^ G.m + 2 * G.l J + 10 * G.V J ≤ XB)
    (hRB : (R + 1) * 2 ^ G.k + 23 * G.V J ≤ RB)
    {zc : ℤ → ℤ × ℤ}
    (hzc : ∀ ξ, ξmin ≤ ξ → ξ ≤ ξmax → (zc ξ).1 = ξ ∧ zc ξ ∈ usableSet (badSet G.M ω) ∧
      |rc G.b (zc ξ) - r₀| ≤ 2 * G.h₀ + 1)
    (hρ : (2 * G.h₀ + 1 : ℝ) ≤ 23 * G.V J) :
    MChain.Hyp ω G.b G.m₀ r₀ (G.l J + 10 * G.V J) (23 * G.V J) zc G.l G.ex J ((G.m + 2) / 4)
      ξmin ξmax := by
  refine ⟨hm, ex_nonneg hK, by positivity, fun ξ h1 h2 => (hzc ξ h1 h2).1,
    fun ξ h1 h2 => (hzc ξ h1 h2).2.2.trans hρ, l_pos, l_jm, fun j _ => l_dvd_succ j,
    fun j _ => l_le_succ j, ?_⟩
  intro j hJ hjm ξ hdvd hξ1 hξ2
  obtain ⟨c, hc⟩ := hdvd
  have hl0 : (0 : ℤ) < G.l j := by exact_mod_cast l_pos j
  have hw0 : 0 < G.w j := by unfold w; positivity
  have hw0R : (0 : ℝ) < G.w j := by exact_mod_cast hw0
  have hj1 : 1 ≤ j := le_trans hJ1 hJ
  have hlJ : G.l j ≤ G.l J := l_anti hJ
  have hVJ : G.V j ≤ G.V J := V_anti hJ1 (j - J) j (by omega) (by omega)
  have hlJR : (G.l j : ℝ) ≤ G.l J := by exact_mod_cast hlJ
  have hVJR : (G.V j : ℝ) ≤ G.V J := by exact_mod_cast hVJ
  -- the column index
  have hcx : |c| ≤ Cx A j := by
    have h1 := hξ ξ hξ1 (by linarith)
    have h2 : ((2 : ℝ) ^ G.m) ≤ 2 ^ (4 * j + 1) * G.l j := by exact_mod_cast two_pow_m_le j
    have hA0 : (0 : ℝ) ≤ (⌈A⌉₊ : ℝ) + 4 := by positivity
    have h3 : |(c : ℝ)| * G.l j ≤ ((⌈A⌉₊ : ℝ) + 4) * 2 ^ (4 * j + 1) * G.l j := by
      rw [hc] at h1
      push_cast at h1
      rw [abs_mul, abs_of_pos (by exact_mod_cast hl0 : (0 : ℝ) < G.l j), mul_comm] at h1
      calc |(c : ℝ)| * G.l j ≤ (⌈A⌉₊ + 4) * 2 ^ G.m := h1
        _ ≤ (⌈A⌉₊ + 4) * (2 ^ (4 * j + 1) * G.l j) := by gcongr
        _ = _ := by ring
    have h4 : |(c : ℝ)| ≤ ((⌈A⌉₊ : ℝ) + 4) * 2 ^ (4 * j + 1) :=
      le_of_mul_le_mul_right h3 (by exact_mod_cast hl0)
    have : ((|c| : ℤ) : ℝ) ≤ ((Cx A j : ℕ) : ℝ) := by
      rw [Int.cast_abs]; simp only [Cx]; push_cast; exact h4
    exact_mod_cast this
  -- the bin
  set z := ⌊r₀ / G.w j⌋ with hz
  have hz1 : (z : ℝ) * G.w j ≤ r₀ := by
    have := Int.floor_le (r₀ / G.w j); rwa [le_div_iff₀ hw0R] at this
  have hz2 : r₀ ≤ ((z : ℝ) + 1) * G.w j := by
    have := Int.lt_floor_add_one (r₀ / G.w j); rw [div_lt_iff₀ hw0R] at this; linarith
  have hsj : (2 : ℝ) ^ G.k = 2 ^ j * G.w j := by
    unfold w; push_cast; rw [← pow_add]; congr 1; omega
  have hczz : |z| ≤ Cz R j := by
    have h1 : |r₀ / G.w j| ≤ R * 2 ^ j := by
      rw [abs_div, abs_of_pos hw0R, div_le_iff₀ hw0R]
      rw [hsj] at hr₀; linarith
    have h2 : (z : ℝ) ≤ r₀ / G.w j := Int.floor_le _
    have h3 : r₀ / G.w j < z + 1 := Int.lt_floor_add_one _
    rw [abs_le] at h1
    have hR1 : R ≤ ⌈R⌉₊ := Nat.le_ceil R
    have h2j : (0 : ℝ) ≤ 2 ^ j := by positivity
    have : |(z : ℝ)| ≤ ((⌈R⌉₊ : ℝ) + 1) * 2 ^ j + 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have : ((|z| : ℤ) : ℝ) ≤ ((Cz R j : ℕ) : ℝ) := by
      rw [Int.cast_abs]; simp only [Cz]; push_cast; exact this
    exact_mod_cast this
  have hcell := hgrid j hJ (by have := (Nat.le_div_iff_mul_le (by norm_num)).1 hjm; omega)
    c hcx z hczz
  have hξc : c * (G.l j : ℤ) = ξ := by rw [hc]; ring
  rw [hξc] at hcell
  -- holes on the cell region
  have hsmc : ∀ y ∈ G.cellReg j ξ z, SmallAt (badSet G.M ω) G.h₀ y := by
    rintro y ⟨y1, y2, y3⟩
    have hξR := hξ ξ hξ1 (by linarith)
    rw [abs_le] at hξR
    refine hsm y ?_ ?_
    · rw [abs_le]; constructor <;> linarith
    · have hzw : |(z : ℝ) * G.w j| ≤ R * 2 ^ G.k + G.w j := by
        rw [abs_le] at hr₀ ⊢; constructor <;> nlinarith
      have hwk : (G.w j : ℝ) ≤ 2 ^ G.k := by
        rw [hsj]; have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num); nlinarith
      have := abs_sub_abs_le_abs_sub (rc G.b y) ((z : ℝ) * G.w j)
      have hV0 : (0 : ℝ) ≤ G.V J := by positivity
      linarith
  obtain ⟨hz1', hz2'⟩ := hzc ξ hξ1 (by linarith)
  obtain ⟨hq1, hq2, hq3⟩ := hzc (ξ + G.l j) (by linarith) hξ2
  obtain ⟨w, hwc, hws⟩ := cell_connect hb hK hm (show 1 ≤ G.T j by unfold T; nlinarith)
    (hw j hJ hjm) hcell hsmc ⟨hz1, hz2⟩ hz1' hq1 hz2'.2 hq3 hz2'.1 hq2
  refine ⟨w, hwc, fun x hx => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hws x hx
  refine ⟨by linarith, by linarith, by linarith⟩

end GP

end AhlbergHoffman.R413
