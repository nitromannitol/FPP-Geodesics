/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Grid.Hyp

/-!
# Entrances and exits

* `colPt`: a usable vertex on a column within `2h + 1` of a transverse target, found
  by moving vertically out of a small hole (`exists_exit`);
* `GP.exists_entrance`, `GP.exists_exit'`: on the grid event with small holes, a usable vertex
  `p` is entered from a usable vertex on the coarse column `X_p^- = (⌊x(p)/l_J⌋ - 1) l_J` and left
  to one on `X_p^+ = (⌊x(p)/l_J⌋ + 2) l_J`, at cost `m₀ |Δx| + Σ_{j ≥ J} 15 ex_j`,
  inside a band around the target.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Planar

open Classical in
/-- A usable vertex on column `ξ` near the transverse target `r₀` (junk if none). -/
noncomputable def colPt (M : ℝ≥0) (h₀ : ℕ) (b r₀ : ℝ) (ω : Config) (ξ : ℤ) : ℤ × ℤ :=
  if h : ∃ y : ℤ × ℤ, y.1 = ξ ∧ y ∈ usableSet (badSet M ω) ∧ |rc b y - r₀| ≤ 2 * h₀ + 1 then
    Classical.choose h else (ξ, 0)

theorem colPt_spec {M : ℝ≥0} {h₀ : ℕ} {b r₀ : ℝ} {ω : Config} {ξ : ℤ}
    (hsm : SmallAt (badSet M ω) h₀ (ξ, ⌊b * ξ + r₀⌋)) :
    (colPt M h₀ b r₀ ω ξ).1 = ξ ∧ colPt M h₀ b r₀ ω ξ ∈ usableSet (badSet M ω) ∧
      |rc b (colPt M h₀ b r₀ ω ξ) - r₀| ≤ 2 * h₀ + 1 := by
  have hex : ∃ y : ℤ × ℤ, y.1 = ξ ∧ y ∈ usableSet (badSet M ω) ∧ |rc b y - r₀| ≤ 2 * h₀ + 1 := by
    obtain ⟨t, ht, htC⟩ := exists_exit (Bd := badSet M ω) (e := (0, 1))
      (by rw [adj_iff_coord]; simp) hsm
    refine ⟨_, by simp, htC, ?_⟩
    have h1 := Int.floor_le (b * ξ + r₀)
    have h2 := Int.lt_floor_add_one (b * ξ + r₀)
    have ht' : (t : ℝ) ≤ 2 * h₀ := by exact_mod_cast ht
    simp only [rc, Prod.snd_add, Prod.fst_add, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one,
      add_zero]
    push_cast
    rw [abs_le]; constructor <;> nlinarith [show (0 : ℝ) ≤ t by positivity]
  simp only [colPt, dite_eq_left hex]
  exact Classical.choose_spec hex

namespace GP

variable {G : GP}

/-- The common numerical hypotheses of entrances and exits. -/
structure EHyp (G : GP) (J : ℕ) (A R XB RB : ℝ) : Prop where
  hb : |G.b| ≤ 1
  hK : 0 ≤ G.Kc
  hm : 0 ≤ G.m₀
  hJ1 : 1 ≤ J
  hcq : 1 ≤ G.cq
  hJm : 4 * J ≤ G.m + 2
  hk : (G.m + 2) / 4 < G.k
  hw : ∀ j, J ≤ j → j ≤ (G.m + 2) / 4 → 6 * G.h₀ + 4 ≤ G.w j
  hR : 0 ≤ R
  hA : 0 ≤ A
  hXB : ((⌈A⌉₊ : ℝ) + 4) * 2 ^ G.m + 2 * G.l J + 10 * G.V J ≤ XB
  hRB : (R + 1) * 2 ^ G.k + 23 * G.V J ≤ RB
  hρ : (2 * G.h₀ + 1 : ℝ) ≤ 23 * G.V J
  hlJ : 2 * (G.l J : ℝ) ≤ 2 ^ G.m

/-- **The entrance**: from a usable vertex on the coarse column `X_p^-` to `p`. -/
theorem exists_entrance {J : ℕ} {A R XB RB : ℝ} (H : G.EHyp J A R XB RB) {ω : Config}
    (hgrid : G.gridGood J A R ω)
    (hsm : ∀ y : ℤ × ℤ, |(y.1 : ℝ)| ≤ XB → |rc G.b y| ≤ RB → SmallAt (badSet G.M ω) G.h₀ y)
    {p : ℤ × ℤ} (hpC : p ∈ usableSet (badSet G.M ω)) (hpx : |(p.1 : ℝ)| ≤ A * 2 ^ G.m)
    (hpr : |rc G.b p| ≤ R * 2 ^ G.k) :
    ∃ y : ℤ × ℤ, (G.l J : ℤ) ∣ y.1 ∧ (y.1 : ℝ) ≤ p.1 - G.l J ∧ (p.1 : ℝ) - 2 * G.l J ≤ y.1 ∧
      |rc G.b y - rc G.b p| ≤ 2 * G.h₀ + 1 ∧ ∃ w : grid.Walk y p,
        (walkCost ω w : ℝ) ≤ G.m₀ * ((p.1 - y.1 : ℤ) : ℝ) + MChain.Etot G.ex J ((G.m + 2) / 4) ∧
          ∀ x ∈ w.support, MChain.Conf G.b (rc G.b p) (G.l J + 10 * G.V J) (23 * G.V J)
            y.1 p.1 x := by
  classical
  set L := (G.l J : ℤ) with hL
  have hL0 : (0 : ℤ) < L := by rw [hL]; exact_mod_cast l_pos (G := G) J
  have hJm := H.hJm
  set X₁ := (p.1 / L - 1) * L with hX₁
  have hmod := Int.emod_add_ediv_mul p.1 L
  have hm0 := Int.emod_nonneg p.1 hL0.ne'
  have hmL := Int.emod_lt_of_pos p.1 hL0
  have hX₁a : X₁ ≤ p.1 - L := by rw [hX₁]; linarith
  have hX₁b : p.1 - 2 * L < X₁ := by rw [hX₁]; linarith
  have hdvd : L ∣ X₁ := dvd_mul_left _ _
  set r₀ := rc G.b p
  set zc : ℤ → ℤ × ℤ := fun ξ => if ξ = p.1 then p else colPt G.M G.h₀ G.b r₀ ω ξ with hzc
  have hLR : (L : ℝ) = G.l J := rfl
  have hX₁aR : (X₁ : ℝ) ≤ p.1 - G.l J := by exact_mod_cast hX₁a
  have hX₁bR : (p.1 : ℝ) - 2 * G.l J ≤ X₁ := by exact_mod_cast hX₁b.le
  have hlJ0 : (0 : ℝ) ≤ G.l J := by positivity
  have hrange : ∀ ξ : ℤ, X₁ ≤ ξ → ξ ≤ p.1 → |(ξ : ℝ)| ≤ (⌈A⌉₊ + 4) * 2 ^ G.m := by
    intro ξ h1 h2
    have h1R : (X₁ : ℝ) ≤ ξ := by exact_mod_cast h1
    have h2R : (ξ : ℝ) ≤ p.1 := by exact_mod_cast h2
    have hA1 : A ≤ ⌈A⌉₊ := Nat.le_ceil A
    have h2m : (0 : ℝ) ≤ 2 ^ G.m := by positivity
    have hlJ := H.hlJ
    rw [abs_le] at hpx ⊢; constructor <;> nlinarith
  have hzcP : ∀ ξ, X₁ ≤ ξ → ξ ≤ p.1 → (zc ξ).1 = ξ ∧ zc ξ ∈ usableSet (badSet G.M ω) ∧
      |rc G.b (zc ξ) - r₀| ≤ 2 * G.h₀ + 1 := by
    intro ξ h1 h2
    by_cases hξ : ξ = p.1
    · subst hξ
      have : zc p.1 = p := by simp [hzc]
      rw [this]
      refine ⟨rfl, hpC, ?_⟩
      simp only [r₀, sub_self, abs_zero]; positivity
    · simp only [hzc, hξ, ite_false]
      refine colPt_spec (hsm _ ?_ ?_)
      · have := hrange ξ h1 h2
        have := H.hXB
        have : (0 : ℝ) ≤ 2 * G.l J + 10 * G.V J := by positivity
        simp only; linarith
      · have h1 := Int.floor_le (G.b * ξ + r₀)
        have h2 := Int.lt_floor_add_one (G.b * ξ + r₀)
        have := H.hRB
        have hV : (0 : ℝ) ≤ 23 * G.V J := by positivity
        have h2k : (1 : ℝ) ≤ 2 ^ G.k := one_le_pow₀ (by norm_num)
        simp only [rc]
        rw [abs_le] at hpr ⊢; constructor <;> nlinarith
  have HC := chainHyp H.hb H.hK H.hm H.hJ1 H.hcq H.hk H.hw hgrid hsm (r₀ := r₀) hpr H.hR
    (ξmin := X₁) (ξmax := p.1) hrange H.hXB H.hRB hzcP H.hρ
  obtain ⟨w, hwc, hws⟩ := MChain.exists_chain HC ((G.m + 2) / 4 - J) J (by omega) le_rfl X₁ p.1
    le_rfl le_rfl (by linarith) (by linarith) (Or.inl hdvd)
  have hzp : zc p.1 = p := by simp [hzc]
  obtain ⟨hy1, -, hy3⟩ := hzcP X₁ le_rfl (by linarith)
  refine ⟨zc X₁, by rw [hy1]; exact hdvd, by rw [hy1]; exact hX₁aR, by rw [hy1]; exact hX₁bR,
    hy3, w.copy rfl hzp, ?_, fun x hx => ?_⟩
  · rw [AhlbergHoffman.Glue.walkCost_copy, hy1]; exact hwc
  · rw [Walk.support_copy] at hx
    rw [hy1]; exact hws x hx

/-- **The exit**: from `q` to a usable vertex on the coarse column `X_q^+`. -/
theorem exists_exit' {J : ℕ} {A R XB RB : ℝ} (H : G.EHyp J A R XB RB) {ω : Config}
    (hgrid : G.gridGood J A R ω)
    (hsm : ∀ y : ℤ × ℤ, |(y.1 : ℝ)| ≤ XB → |rc G.b y| ≤ RB → SmallAt (badSet G.M ω) G.h₀ y)
    {q : ℤ × ℤ} (hqC : q ∈ usableSet (badSet G.M ω)) (hqx : |(q.1 : ℝ)| ≤ A * 2 ^ G.m)
    (hqr : |rc G.b q| ≤ R * 2 ^ G.k) :
    ∃ y : ℤ × ℤ, (G.l J : ℤ) ∣ y.1 ∧ (q.1 : ℝ) + G.l J ≤ y.1 ∧ (y.1 : ℝ) ≤ q.1 + 2 * G.l J ∧
      |rc G.b y - rc G.b q| ≤ 2 * G.h₀ + 1 ∧ ∃ w : grid.Walk q y,
        (walkCost ω w : ℝ) ≤ G.m₀ * ((y.1 - q.1 : ℤ) : ℝ) + MChain.Etot G.ex J ((G.m + 2) / 4) ∧
          ∀ x ∈ w.support, MChain.Conf G.b (rc G.b q) (G.l J + 10 * G.V J) (23 * G.V J)
            q.1 y.1 x := by
  classical
  set L := (G.l J : ℤ) with hL
  have hL0 : (0 : ℤ) < L := by rw [hL]; exact_mod_cast l_pos (G := G) J
  have hJm := H.hJm
  set X₂ := (q.1 / L + 2) * L with hX₂
  have hmod := Int.emod_add_ediv_mul q.1 L
  have hm0 := Int.emod_nonneg q.1 hL0.ne'
  have hmL := Int.emod_lt_of_pos q.1 hL0
  have hX₂a : q.1 + L < X₂ := by rw [hX₂]; linarith
  have hX₂b : X₂ ≤ q.1 + 2 * L := by rw [hX₂]; linarith
  have hdvd : L ∣ X₂ := dvd_mul_left _ _
  set r₀ := rc G.b q
  set zc : ℤ → ℤ × ℤ := fun ξ => if ξ = q.1 then q else colPt G.M G.h₀ G.b r₀ ω ξ with hzc
  have hX₂aR : (q.1 : ℝ) + G.l J ≤ X₂ := by exact_mod_cast hX₂a.le
  have hX₂bR : (X₂ : ℝ) ≤ q.1 + 2 * G.l J := by exact_mod_cast hX₂b
  have hlJ0 : (0 : ℝ) ≤ G.l J := by positivity
  have hrange : ∀ ξ : ℤ, q.1 ≤ ξ → ξ ≤ X₂ → |(ξ : ℝ)| ≤ (⌈A⌉₊ + 4) * 2 ^ G.m := by
    intro ξ h1 h2
    have h1R : (q.1 : ℝ) ≤ ξ := by exact_mod_cast h1
    have h2R : (ξ : ℝ) ≤ X₂ := by exact_mod_cast h2
    have hA1 : A ≤ ⌈A⌉₊ := Nat.le_ceil A
    have h2m : (0 : ℝ) ≤ 2 ^ G.m := by positivity
    have hlJ := H.hlJ
    rw [abs_le] at hqx ⊢; constructor <;> nlinarith
  have hzcP : ∀ ξ, q.1 ≤ ξ → ξ ≤ X₂ → (zc ξ).1 = ξ ∧ zc ξ ∈ usableSet (badSet G.M ω) ∧
      |rc G.b (zc ξ) - r₀| ≤ 2 * G.h₀ + 1 := by
    intro ξ h1 h2
    by_cases hξ : ξ = q.1
    · subst hξ
      have : zc q.1 = q := by simp [hzc]
      rw [this]
      refine ⟨rfl, hqC, ?_⟩
      simp only [r₀, sub_self, abs_zero]; positivity
    · simp only [hzc, hξ, ite_false]
      refine colPt_spec (hsm _ ?_ ?_)
      · have := hrange ξ h1 h2
        have := H.hXB
        have : (0 : ℝ) ≤ 2 * G.l J + 10 * G.V J := by positivity
        simp only; linarith
      · have h1 := Int.floor_le (G.b * ξ + r₀)
        have h2 := Int.lt_floor_add_one (G.b * ξ + r₀)
        have := H.hRB
        have hV : (0 : ℝ) ≤ 23 * G.V J := by positivity
        have h2k : (1 : ℝ) ≤ 2 ^ G.k := one_le_pow₀ (by norm_num)
        simp only [rc]
        rw [abs_le] at hqr ⊢; constructor <;> nlinarith
  have HC := chainHyp H.hb H.hK H.hm H.hJ1 H.hcq H.hk H.hw hgrid hsm (r₀ := r₀) hqr H.hR
    (ξmin := q.1) (ξmax := X₂) hrange H.hXB H.hRB hzcP H.hρ
  obtain ⟨w, hwc, hws⟩ := MChain.exists_chain HC ((G.m + 2) / 4 - J) J (by omega) le_rfl q.1 X₂
    le_rfl le_rfl (by linarith) (by linarith) (Or.inr hdvd)
  have hzq : zc q.1 = q := by simp [hzc]
  obtain ⟨hy1, -, hy3⟩ := hzcP X₂ (by linarith) le_rfl
  refine ⟨zc X₂, by rw [hy1]; exact hdvd, by rw [hy1]; exact hX₂aR, by rw [hy1]; exact hX₂bR,
    hy3, w.copy hzq rfl, ?_, fun x hx => ?_⟩
  · rw [AhlbergHoffman.Glue.walkCost_copy, hy1]; exact hwc
  · rw [Walk.support_copy] at hx
    rw [hy1]; exact hws x hx

end GP

end AhlbergHoffman.R413
