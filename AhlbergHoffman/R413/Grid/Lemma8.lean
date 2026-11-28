/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Grid.Arith

/-!
# The deficient-path lemma

`lemma8Statement : Lemma8Statement`. Proof: fix the level `J` so that the grid
event fails with probability at most `δ/4` and the multiscale excess is at most `εs/16`; then, with
holes of size `7k`, the deficient-path event is covered by the grid
failure, the hole failure, and boundedly many translates of the fast-crossing event between coarse
columns (`GP.lemma8_cover`), each of which is rare by the fast-crossing lemma (`lemma5Statement`)
once `k` and `m - k` are large. The order of limits matters: `J` and every coarse-pair constant are fixed
before the fast-crossing lemma is applied.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge

namespace GP

variable {G : GP}

/-- The probability of the Lemma 8 event from the three bounds of the covering. -/
theorem lemma8_bound {P : Measure Config} {J : ℕ} {A R XB RB : ℝ} (H : G.EHyp J A R XB RB)
    (hm₀ : 0 < G.m₀) {aL aR ε A' R' : ℝ} (hε : 0 < ε)
    (hN1 : ∀ a, (a = aL ∨ a = aR) → (|G.m₀| + 2 * |a|) * (2 * G.h₀ + 1) * 2 +
      |a| * (2 * (2 * G.h₀ + 1)) + 2 * MChain.Etot G.ex J ((G.m + 2) / 4) ≤ ε * 2 ^ G.k / 2)
    (hN3 : ∀ a, (a = aL ∨ a = aR) → 2 * |a| * (R * 2 ^ G.k) ≤ G.m₀ * G.l J)
    (hΛ : 10 * (G.V J : ℝ) ≤ G.l J) (hA' : (2 * A + 4) * 2 ^ G.m ≤ A' * G.l J) (hA'0 : 0 ≤ A')
    (hR' : R * 2 ^ G.k + 23 * G.V J + 1 ≤ R' * 2 ^ G.k) {NC : ℕ}
    (hNC : (A + 1) * 2 ^ G.m ≤ NC * G.l J) {δ₁ δ₂ δ₅ : ℝ≥0∞}
    (hgrid : P {ω | ¬ G.gridGood J A R ω} ≤ δ₁) (hhole : P (G.holeFail XB RB) ≤ δ₂)
    (hfast : ∀ a, (a = aL ∨ a = aR) → ∀ c₁ ∈ Finset.Icc (-(NC : ℤ)) NC,
      ∀ c₂ ∈ Finset.Icc (-(NC : ℤ)) NC, P (G.fastAt J a A' R' ε c₁ c₂) ≤ δ₅) :
    P (defEvent G.m₀ aL aR G.b A R ε (2 ^ G.m) (2 ^ G.k)) ≤
      δ₁ + δ₂ + (((2 * NC + 1) ^ 2 : ℕ) : ℝ≥0∞) * (δ₅ + δ₅) := by
  refine (measure_mono (lemma8_cover H hm₀ hε hN1 hN3 hΛ hA' hA'0 hR' hNC)).trans ?_
  refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add hgrid hhole)) ?_)
  have hcard : (Finset.Icc (-(NC : ℤ)) NC).card = 2 * NC + 1 := by
    rw [Int.card_Icc]; omega
  calc P (⋃ c₁ ∈ Finset.Icc (-(NC : ℤ)) NC, ⋃ c₂ ∈ Finset.Icc (-(NC : ℤ)) NC,
        (G.fastAt J aR A' R' ε c₁ c₂ ∪ G.fastAt J aL A' R' ε c₁ c₂))
      ≤ ∑ c₁ ∈ Finset.Icc (-(NC : ℤ)) NC, ∑ c₂ ∈ Finset.Icc (-(NC : ℤ)) NC,
          (P (G.fastAt J aR A' R' ε c₁ c₂) + P (G.fastAt J aL A' R' ε c₁ c₂)) := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun c₁ _ => ?_)
        exact (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun c₂ _ => measure_union_le _ _)
    _ ≤ ∑ _c₁ ∈ Finset.Icc (-(NC : ℤ)) NC, ∑ _c₂ ∈ Finset.Icc (-(NC : ℤ)) NC, (δ₅ + δ₅) :=
        Finset.sum_le_sum fun c₁ h₁ => Finset.sum_le_sum fun c₂ h₂ =>
          add_le_add (hfast aR (Or.inr rfl) c₁ h₁ c₂ h₂) (hfast aL (Or.inl rfl) c₁ h₁ c₂ h₂)
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, hcard, nsmul_eq_mul, nsmul_eq_mul]
        push_cast; ring

/-- A translate of the event (4.4) between coarse columns is rare, by Lemma 5. -/
theorem measure_fastAt_le {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) {J : ℕ} {a A' R' ε : ℝ} {δ₅ : ℝ≥0∞} {s₀ D₀ : ℕ}
    (h5 : ∀ s n : ℕ, s₀ ≤ s → D₀ * s ≤ n → n ≤ s ^ 4 →
      P (fastEvent G.m₀ a G.b A' R' (ε / 2) s n) ≤ δ₅)
    (hs : s₀ ≤ 2 ^ G.k) (hD : D₀ * 2 ^ G.k ≤ G.l J) {NC : ℕ}
    (hn : 2 * NC * G.l J ≤ (2 ^ G.k) ^ 4) {c₁ c₂ : ℤ} (h₁ : c₁ ∈ Finset.Icc (-(NC : ℤ)) NC)
    (h₂ : c₂ ∈ Finset.Icc (-(NC : ℤ)) NC) : P (G.fastAt J a A' R' ε c₁ c₂) ≤ δ₅ := by
  unfold fastAt
  split_ifs with hlt
  · rw [measure_preimage_comp_edgeShift hP]
    rw [Finset.mem_Icc] at h₁ h₂
    have hl0 : (0 : ℤ) < G.l J := by exact_mod_cast l_pos (G := G) J
    have hge : (G.l J : ℤ) ≤ (c₂ - c₁) * G.l J := by nlinarith
    have hle : (c₂ - c₁) * G.l J ≤ 2 * NC * (G.l J : ℤ) := by nlinarith
    refine h5 _ _ hs ?_ ?_
    · have hD' : ((D₀ * 2 ^ G.k : ℕ) : ℤ) ≤ (G.l J : ℤ) := by exact_mod_cast hD
      have : ((D₀ * 2 ^ G.k : ℕ) : ℤ) ≤ ((c₂ - c₁) * G.l J).toNat := by
        rw [Int.toNat_of_nonneg (by omega)]
        exact hD'.trans hge
      exact_mod_cast this
    · have : (((c₂ - c₁) * G.l J).toNat : ℤ) ≤ (((2 ^ G.k) ^ 4 : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega)]
        exact hle.trans (by exact_mod_cast hn)
      exact_mod_cast this
  · simp

end GP

namespace GP

/-- The numerical facts at one scale. -/
theorem scale_facts {k m J D : ℕ} (hm : k + (4 * J + 1 + D) ≤ m) :
    (2 : ℝ) ^ m = 2 ^ (4 * J + 1) * (2 : ℝ) ^ (m - 4 * J - 1) ∧
      (2 : ℝ) ^ k * 2 ^ D ≤ (2 : ℝ) ^ (m - 4 * J - 1) ∧ (D : ℝ) ≤ 2 ^ D ∧
        2 * (2 : ℝ) ^ (m - 4 * J - 1) ≤ 2 ^ m := by
  have h1 : (2 : ℝ) ^ m = 2 ^ (4 * J + 1) * (2 : ℝ) ^ (m - 4 * J - 1) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (2 : ℝ) ^ k * 2 ^ D ≤ (2 : ℝ) ^ (m - 4 * J - 1) := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (D : ℝ) ≤ 2 ^ D := by exact_mod_cast (Nat.lt_two_pow_self).le
  refine ⟨h1, h2, h3, ?_⟩
  rw [show (2 : ℝ) ^ m = 2 ^ (4 * J) * (2 * 2 ^ (m - 4 * J - 1)) by
    rw [← pow_succ', ← pow_add]; congr 1; omega]
  have : (1 : ℝ) ≤ 2 ^ (4 * J) := one_le_pow₀ (by norm_num)
  have : (0 : ℝ) ≤ 2 * 2 ^ (m - 4 * J - 1) := by positivity
  nlinarith

end GP

namespace GP

variable {G : GP}

/-- The numerical hypotheses of the covering at one scale. -/
theorem scale_numerics {J Dbig k₂ : ℕ} {A R ε Lmax : ℝ} {aL aR : ℝ} (hb : |G.b| ≤ 1)
    (hK0 : 0 ≤ G.Kc) (hm₀ : 0 < G.m₀) (hcq : 1 ≤ G.cq) (hh₀ : G.h₀ = 7 * G.k) (hA : 0 < A)
    (hR : 0 < R) (hJ1 : 1 ≤ J) (hm : G.k + (4 * J + 1 + Dbig) ≤ G.m)
    (hm3 : G.m ≤ 3 * G.k) (hk2 : 4 * k₂ + 3 ≤ G.k)
    (hk₂ : ∀ n ≥ k₂, (214 : ℝ) * n + 214 ≤ 1 * 2 ^ n)
    (hLmax : Lmax = |G.m₀| + 2 * |aL| + 2 * |aR| + 1)
    (hk₁ : 42 * Lmax * G.k + 42 * Lmax ≤ ε / 4 * 2 ^ G.k)
    (hEJ : 120 * (G.Kc + 2 * G.M * (2772 * G.cq + 32)) * (3 / 4 : ℝ) ^ J ≤ ε / 8)
    (hDb1 : 2 * Lmax * R / G.m₀ ≤ Dbig) (hDb2 : (10 * (30 * G.cq * J + 12) : ℝ) ≤ Dbig) :
    G.EHyp J A R (((⌈A⌉₊ : ℝ) + 4) * 2 ^ G.m + 2 * G.l J + 10 * G.V J)
        ((R + 1) * 2 ^ G.k + 23 * G.V J) ∧
      (∀ a, (a = aL ∨ a = aR) → (|G.m₀| + 2 * |a|) * (2 * G.h₀ + 1) * 2 +
        |a| * (2 * (2 * G.h₀ + 1)) + 2 * MChain.Etot G.ex J ((G.m + 2) / 4) ≤ ε * 2 ^ G.k / 2) ∧
      (∀ a, (a = aL ∨ a = aR) → 2 * |a| * (R * 2 ^ G.k) ≤ G.m₀ * G.l J) ∧
      10 * (G.V J : ℝ) ≤ G.l J ∧
      (2 * A + 4) * 2 ^ G.m ≤ (2 * A + 4) * 2 ^ (4 * J + 1) * G.l J ∧
      R * 2 ^ G.k + 23 * G.V J + 1 ≤ (R + 23 * (30 * G.cq * J + 12) + 1) * 2 ^ G.k ∧
      (A + 1) * 2 ^ G.m ≤ (((⌈A⌉₊ + 1) * 2 ^ (4 * J + 1) : ℕ) : ℝ) * G.l J ∧
      (G.V J : ℝ) ≤ (30 * G.cq * J + 12) * 2 ^ G.k ∧ (2 : ℝ) ^ G.k * Dbig ≤ G.l J := by
  obtain ⟨hLl, hlJk, hDb, hlJm⟩ := scale_facts (k := G.k) (m := G.m) (J := J) (D := Dbig) hm
  have hlJ : (G.l J : ℝ) = 2 ^ (G.m - 4 * J - 1) := by simp [GP.l]
  have hwj : ∀ j, (G.w j : ℝ) = 2 ^ (G.k - j) := by intro j; simp [GP.w]
  have hJm : 4 * J ≤ G.m + 2 := by omega
  have hmk : (G.m + 2) / 4 < G.k := by omega
  have hwbig : 42 * (G.k : ℝ) + 4 ≤ 2 ^ ((G.k - 2) / 4) := by
    have h := hk₂ ((G.k - 2) / 4) (by omega)
    have : (G.k : ℝ) ≤ 4 * (((G.k - 2) / 4 : ℕ) : ℝ) + 5 := by
      have : G.k ≤ 4 * ((G.k - 2) / 4) + 5 := by omega
      exact_mod_cast this
    linarith
  have hw : ∀ j, J ≤ j → j ≤ (G.m + 2) / 4 → 6 * G.h₀ + 4 ≤ G.w j := by
    intro j hj1 hj2
    have h1 : (G.k - 2) / 4 ≤ G.k - j := by omega
    have h2 : (2 : ℝ) ^ ((G.k - 2) / 4) ≤ 2 ^ (G.k - j) := pow_le_pow_right₀ (by norm_num) h1
    have : ((6 * G.h₀ + 4 : ℕ) : ℝ) ≤ (G.w j : ℝ) := by rw [hwj, hh₀]; push_cast; linarith
    exact_mod_cast this
  have hwJ : 6 * G.h₀ + 4 ≤ G.w J := hw J le_rfl (by omega)
  have hVJ : (G.V J : ℝ) ≤ (30 * G.cq * J + 12) * 2 ^ G.k := by
    simp only [GP.V, GP.T]; push_cast
    rw [hwj]
    have : (2 : ℝ) ^ (G.k - J) ≤ 2 ^ G.k := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (0 : ℝ) ≤ 30 * ((G.cq : ℝ) * J) + 12 := by positivity
    nlinarith
  have hVw : (G.w J : ℝ) ≤ G.V J := by
    have : G.w J ≤ G.V J := by simp only [GP.V]; nlinarith
    exact_mod_cast this
  have hρ : (2 * G.h₀ + 1 : ℝ) ≤ 23 * G.V J := by
    have : ((6 * G.h₀ + 4 : ℕ) : ℝ) ≤ G.w J := by exact_mod_cast hwJ
    push_cast at this; linarith
  have hs1 : (1 : ℝ) ≤ 2 ^ G.k := one_le_pow₀ (by norm_num)
  have hlJD : (2 : ℝ) ^ G.k * Dbig ≤ G.l J := by
    rw [hlJ]; have : (0 : ℝ) ≤ 2 ^ G.k := by positivity
    nlinarith
  have hEt : MChain.Etot G.ex J ((G.m + 2) / 4) ≤
      120 * (G.Kc + 2 * G.M * (2772 * G.cq + 32)) * 2 ^ G.k * (3 / 4) ^ J :=
    Etot_le hK0 hcq hJ1 (by omega)
  have h2k0 : (0 : ℝ) ≤ 2 ^ G.k := by positivity
  have hΛ : 10 * (G.V J : ℝ) ≤ G.l J := by
    have := mul_le_mul_of_nonneg_right hDb2 h2k0
    linarith
  refine ⟨⟨hb, hK0, hm₀.le, hJ1, hcq, hJm, hmk, hw, hR.le, hA.le, le_rfl, le_rfl, hρ,
    by rw [hlJ]; exact hlJm⟩, fun a ha => ?_, fun a ha => ?_, hΛ, ?_, ?_, ?_, hVJ,
    hlJD⟩
  · have ha' : 2 * |G.m₀| + 6 * |a| ≤ 3 * Lmax := by
      rcases ha with h | h <;> rw [h, hLmax] <;> linarith [abs_nonneg aL, abs_nonneg aR, abs_nonneg G.m₀]
    have hE2 : 2 * MChain.Etot G.ex J ((G.m + 2) / 4) ≤ ε * 2 ^ G.k / 4 := by
      have h3 : (2 : ℝ) ^ G.k * (120 * (G.Kc + 2 * G.M * (2772 * G.cq + 32)) * (3 / 4) ^ J) ≤
          2 ^ G.k * (ε / 8) := mul_le_mul_of_nonneg_left hEJ (by positivity)
      linarith
    rw [hh₀]
    have e : (|G.m₀| + 2 * |a|) * (2 * ((7 * G.k : ℕ) : ℝ) + 1) * 2 +
        |a| * (2 * (2 * ((7 * G.k : ℕ) : ℝ) + 1)) = (2 * |G.m₀| + 6 * |a|) * (14 * G.k + 1) := by
      push_cast; ring
    rw [e]
    have hb1 : (2 * |G.m₀| + 6 * |a|) * (14 * (G.k : ℝ) + 1) ≤ 3 * Lmax * (14 * G.k + 1) :=
      mul_le_mul_of_nonneg_right ha' (by positivity)
    have hL0 : 0 ≤ Lmax := by rw [hLmax]; positivity
    linarith
  · have ha' : 2 * |a| ≤ Lmax := by
      rcases ha with h | h <;> rw [h, hLmax] <;> linarith [abs_nonneg aR, abs_nonneg aL,
        abs_nonneg G.m₀]
    rw [div_le_iff₀ hm₀] at hDb1
    have h1 : G.m₀ * (2 ^ G.k * Dbig) ≤ G.m₀ * G.l J := mul_le_mul_of_nonneg_left hlJD hm₀.le
    have h2 : 2 * |a| * (R * 2 ^ G.k) ≤ Lmax * R * 2 ^ G.k := by
      have := mul_le_mul_of_nonneg_right ha' (show 0 ≤ R * 2 ^ G.k by positivity); linarith
    have h3 := mul_le_mul_of_nonneg_right hDb1 h2k0
    have h4 : 0 ≤ Lmax * R * 2 ^ G.k := by
      have : 0 ≤ Lmax := by rw [hLmax]; positivity
      positivity
    linarith
  · rw [hlJ, hLl]; ring_nf; exact le_rfl
  · linarith
  · rw [hlJ, hLl]; push_cast
    have hA1 := Nat.le_ceil A
    have hX0 : (0 : ℝ) ≤ 2 ^ (4 * J + 1) * 2 ^ (G.m - 4 * J - 1) := by positivity
    have := mul_le_mul_of_nonneg_right (show A + 1 ≤ (⌈A⌉₊ : ℝ) + 1 by linarith) hX0
    linarith

/-- The hole requirement at one scale (holes of size `7k` on a box of side `O(2^{3k})`). -/
theorem scale_hole {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) {θ₀ : ℝ≥0∞} (hNet : NetOK F G.M θ₀) (hb : |G.b| ≤ 1)
    (hh₀ : G.h₀ = 7 * G.k) {J Dbig : ℕ} {A R : ℝ} (hR : 0 ≤ R) (hJ1 : 1 ≤ J)
    (hm : G.k + (4 * J + 1 + Dbig) ≤ G.m) (hm3 : G.m ≤ 3 * G.k) {CB : ℕ}
    (hCB : (⌈A⌉₊ : ℝ) + 7 + R + 23 * (30 * G.cq * J + 12) ≤ CB)
    (hVJ : (G.V J : ℝ) ≤ (30 * G.cq * J + 12) * 2 ^ G.k) (hΛ : 10 * (G.V J : ℝ) ≤ G.l J)
    {δ : ℝ≥0∞} (hk3 : (2⁻¹ : ℝ≥0∞) ^ G.k ≤ δ / 4 / (16 * (((2 * CB + 1) ^ 2 : ℕ) : ℝ≥0∞))) :
    P (G.holeFail (((⌈A⌉₊ : ℝ) + 4) * 2 ^ G.m + 2 * G.l J + 10 * G.V J)
      ((R + 1) * 2 ^ G.k + 23 * G.V J)) ≤ δ / 4 := by
  obtain ⟨hLl, hlJk, hDb, hlJm⟩ := scale_facts (k := G.k) (m := G.m) (J := J) (D := Dbig) hm
  have hlJ : (G.l J : ℝ) = 2 ^ (G.m - 4 * J - 1) := by simp [GP.l]
  have hX : ((⌈A⌉₊ : ℝ) + 4) * 2 ^ G.m + 2 * G.l J + 10 * G.V J +
      ((R + 1) * 2 ^ G.k + 23 * G.V J) ≤ ((CB * 2 ^ (3 * G.k) : ℕ) : ℝ) := by
    have h3k : (2 : ℝ) ^ G.m ≤ 2 ^ (3 * G.k) := pow_le_pow_right₀ (by norm_num) hm3
    have h3k' : (2 : ℝ) ^ G.k ≤ 2 ^ (3 * G.k) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hl2 : 2 * (G.l J : ℝ) ≤ 2 ^ G.m := by rw [hlJ]; exact hlJm
    push_cast
    have hA0 : (0 : ℝ) ≤ (⌈A⌉₊ : ℝ) := by positivity
    have hp : (0 : ℝ) ≤ 2 ^ (3 * G.k) := by positivity
    have hR0 : 0 ≤ R + 23 * (30 * (G.cq : ℝ) * J + 12) + 1 := by positivity
    have e1 : ((⌈A⌉₊ : ℝ) + 4) * 2 ^ G.m ≤ ((⌈A⌉₊ : ℝ) + 4) * 2 ^ (3 * G.k) :=
      mul_le_mul_of_nonneg_left h3k (by positivity)
    have e2 : (R + 1) * 2 ^ G.k + 23 * ((30 * G.cq * J + 12) * 2 ^ G.k) ≤
        (R + 23 * (30 * (G.cq : ℝ) * J + 12) + 1) * 2 ^ (3 * G.k) := by
      have : (R + 1) * 2 ^ G.k + 23 * ((30 * G.cq * J + 12) * 2 ^ G.k) =
          (R + 23 * (30 * (G.cq : ℝ) * J + 12) + 1) * 2 ^ G.k := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h3k' hR0
    have e3 : ((⌈A⌉₊ : ℝ) + 7 + R + 23 * (30 * G.cq * J + 12)) * 2 ^ (3 * G.k) ≤
        CB * 2 ^ (3 * G.k) := mul_le_mul_of_nonneg_right hCB hp
    nlinarith
  refine (measure_holeFail_le hP hNet hb hX).trans ?_
  rw [hh₀]
  have hcard : (((2 * (CB * 2 ^ (3 * G.k)) + 1) ^ 2 : ℕ) : ℝ≥0∞) ≤
      (((2 * CB + 1) ^ 2 : ℕ) : ℝ≥0∞) * 2 ^ (6 * G.k) := by
    have : (2 * (CB * 2 ^ (3 * G.k)) + 1) ^ 2 ≤ (2 * CB + 1) ^ 2 * 2 ^ (6 * G.k) := by
      have h1 : 1 ≤ 2 ^ (3 * G.k) := Nat.one_le_two_pow
      have e : 2 ^ (6 * G.k) = 2 ^ (3 * G.k) * 2 ^ (3 * G.k) := by rw [← pow_add]; congr 1; ring
      have h : 2 * (CB * 2 ^ (3 * G.k)) + 1 ≤ (2 * CB + 1) * 2 ^ (3 * G.k) := by nlinarith
      calc (2 * (CB * 2 ^ (3 * G.k)) + 1) ^ 2 ≤ ((2 * CB + 1) * 2 ^ (3 * G.k)) ^ 2 :=
            Nat.pow_le_pow_left h 2
        _ = (2 * CB + 1) ^ 2 * 2 ^ (6 * G.k) := by rw [e]; ring
    exact_mod_cast this
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hpow : (2 : ℝ≥0∞) ^ (6 * G.k) * (1 / 2) ^ (7 * G.k) = (2⁻¹) ^ G.k := by
    rw [one_div, show 7 * G.k = 6 * G.k + G.k by ring, pow_add, ← mul_assoc, ← mul_pow, h2,
      one_pow, one_mul]
  have hC0 : (16 * (((2 * CB + 1) ^ 2 : ℕ) : ℝ≥0∞)) ≠ 0 := by simp
  have hCt : (16 * (((2 * CB + 1) ^ 2 : ℕ) : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)
  calc (((2 * (CB * 2 ^ (3 * G.k)) + 1) ^ 2 : ℕ) : ℝ≥0∞) * (16 * (1 / 2) ^ (7 * G.k))
      ≤ (((2 * CB + 1) ^ 2 : ℕ) : ℝ≥0∞) * 2 ^ (6 * G.k) * (16 * (1 / 2) ^ (7 * G.k)) := by
        gcongr
    _ = 16 * (((2 * CB + 1) ^ 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (6 * G.k) * (1 / 2) ^ (7 * G.k)) := by
        ring
    _ = 16 * (((2 * CB + 1) ^ 2 : ℕ) : ℝ≥0∞) * (2⁻¹) ^ G.k := by rw [hpow]
    _ ≤ 16 * (((2 * CB + 1) ^ 2 : ℕ) : ℝ≥0∞) *
        (δ / 4 / (16 * (((2 * CB + 1) ^ 2 : ℕ) : ℝ≥0∞))) := by gcongr
    _ = δ / 4 := ENNReal.mul_div_cancel hC0 hCt

/-- The coarse-pair bounds at one scale. -/
theorem scale_mesh {J Dbig : ℕ} {A : ℝ} (hm : G.k + (4 * J + 1 + Dbig) ≤ G.m)
    (hm3 : G.m ≤ 3 * G.k) (hkA : 2 * ⌈A⌉₊ + 2 ≤ G.k) :
    (∀ D₀ : ℕ, D₀ ≤ Dbig → D₀ * 2 ^ G.k ≤ G.l J) ∧
      2 * ((⌈A⌉₊ + 1) * 2 ^ (4 * J + 1)) * G.l J ≤ (2 ^ G.k) ^ 4 := by
  refine ⟨fun D₀ hD₀ => ?_, ?_⟩
  · simp only [GP.l]
    calc D₀ * 2 ^ G.k ≤ 2 ^ Dbig * 2 ^ G.k :=
          Nat.mul_le_mul_right _ (hD₀.trans (Nat.lt_two_pow_self).le)
      _ = 2 ^ (Dbig + G.k) := by rw [pow_add]
      _ ≤ 2 ^ (G.m - 4 * J - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · simp only [GP.l]
    have e : 2 * ((⌈A⌉₊ + 1) * 2 ^ (4 * J + 1)) * 2 ^ (G.m - 4 * J - 1) =
        (2 * ⌈A⌉₊ + 2) * 2 ^ G.m := by
      rw [show 2 ^ G.m = 2 ^ (4 * J + 1) * 2 ^ (G.m - 4 * J - 1) by
        rw [← pow_add]; congr 1; omega]
      ring
    rw [e, ← pow_mul, show G.k * 4 = G.k + 3 * G.k by ring, pow_add]
    exact Nat.mul_le_mul (by have := (Nat.lt_two_pow_self (n := G.k)).le; omega)
      (Nat.pow_le_pow_right (by norm_num) hm3)

end GP

/-- **The deficient-path lemma.** -/
theorem lemma8Statement : Lemma8Statement := by
  intro P _ F _ hP hF μ hμ b hb q₀ hq₀ A R ε hA hR hε δ hδ
  rcases eq_or_ne δ ⊤ with rfl | hδt
  · exact ⟨0, 0, fun _ _ _ _ _ _ => le_top⟩
  by_cases hq1 : 1 ≤ q₀
  · refine ⟨0, 2, fun k m _ hm _ hyp => ?_⟩
    exact absurd ((hyp 1 le_rfl (by omega)).trans_le prob_le_one) (not_lt.2 hq1)
  push Not at hq1
  set m₀ := μ.1 (dirVec b) with hm₀def
  set aL := aLeft μ.1 b with haL
  set aR := aRight μ.1 b with haR
  set K := constK aL aR with hKdef
  have hm₀ : 0 < m₀ := by
    have hne : μ.1 (dirVec b) ≠ 0 := fun h => dirVec_ne_zero b (μ.2 _ h)
    exact lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hne)
  have hK0 : 0 ≤ K := by have := constK_ge aL aR; linarith
  obtain ⟨cq', hcq'⟩ : ∃ c : ℕ, (1 - q₀) ^ (c + 1) ≤ (2⁻¹ : ℝ≥0∞) ^ 7 := by
    have hlt : 1 - q₀ < 1 := ENNReal.sub_lt_self (by norm_num) (by norm_num) hq₀.ne'
    have := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
    obtain ⟨N, hN⟩ := eventually_atTop.1 (this.eventually (Iic_mem_nhds
      (ENNReal.pow_pos (by norm_num) 7 : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ 7)))
    exact ⟨N, hN (N + 1) (by omega)⟩
  set cq := cq' + 1 with hcq
  obtain ⟨M, hNet⟩ := exists_netOK F
  set cE : ℝ := K + 2 * M * (2772 * cq + 32) with hcE
  have hM0 : (0 : ℝ) ≤ M := M.2
  have hcE0 : 0 ≤ cE := add_nonneg hK0 (by positivity)
  set Lmax : ℝ := |m₀| + 2 * |aL| + 2 * |aR| + 1 with hLmax
  have hLmax0 : 0 < Lmax := by positivity
  obtain ⟨J', hJ'1, hJ'2⟩ : ∃ J' : ℕ, 6 * (GP.CAR A R : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (J' + 1) ≤
      δ / 4 ∧ 120 * cE * (3 / 4 : ℝ) ^ (J' + 1) ≤ ε / 8 := by
    have t1 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := 2⁻¹) (by norm_num)) (Or.inr (show 6 * (GP.CAR A R : ℝ≥0∞) ≠ ⊤ by
        exact ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)))
    rw [mul_zero] at t1
    have t2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (120 * cE)
    rw [mul_zero] at t2
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (t1.eventually (Iic_mem_nhds
      (ENNReal.div_pos hδ.ne' (by norm_num : (4 : ℝ≥0∞) ≠ ⊤))))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (t2.eventually (Iic_mem_nhds
      (show (0 : ℝ) < ε / 8 by positivity)))
    exact ⟨N₁ + N₂, hN₁ _ (by omega), hN₂ _ (by omega)⟩
  set J := J' + 1 with hJdef
  have hJ1 : 1 ≤ J := by omega
  set A' : ℝ := (2 * A + 4) * 2 ^ (4 * J + 1) with hA'
  set R' : ℝ := R + 23 * (30 * cq * J + 12) + 1 with hR'
  set NC : ℕ := (⌈A⌉₊ + 1) * 2 ^ (4 * J + 1) with hNC
  set NP : ℕ := (2 * NC + 1) ^ 2 with hNP
  have hNP0 : (NP : ℝ≥0∞) ≠ 0 := by simp [hNP]
  set δ₅ : ℝ≥0∞ := δ / 4 / NP with hδ₅
  have hδ₅0 : 0 < δ₅ := ENNReal.div_pos (ENNReal.div_pos hδ.ne'
    (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)).ne' (ENNReal.natCast_ne_top _)
  obtain ⟨s₀L, D₀L, h5L⟩ := lemma5Statement P F hP hF μ hμ b hb aL (Or.inl rfl) A' R' (ε / 2)
    (by positivity) (by positivity) (by positivity) 4 δ₅ hδ₅0
  obtain ⟨s₀R, D₀R, h5R⟩ := lemma5Statement P F hP hF μ hμ b hb aR (Or.inr rfl) A' R' (ε / 2)
    (by positivity) (by positivity) (by positivity) 4 δ₅ hδ₅0
  set Dbig : ℕ := ⌈2 * Lmax * R / m₀⌉₊ + 10 * (30 * cq * J + 12) + D₀L + D₀R + 1 with hDbig
  have hDb1 : 2 * Lmax * R / m₀ ≤ Dbig := by
    have := Nat.le_ceil (2 * Lmax * R / m₀)
    have h0 : (0 : ℝ) ≤ 10 * (30 * (cq : ℝ) * J + 12) + D₀L + D₀R + 1 := by positivity
    rw [hDbig]; push_cast; linarith
  have hDb2 : (10 * (30 * cq * J + 12) : ℝ) ≤ Dbig := by rw [hDbig]; push_cast; linarith
  obtain ⟨k₁, hk₁⟩ := exists_lin_le_pow (42 * Lmax) (c := ε / 4) (by positivity)
  obtain ⟨k₂, hk₂⟩ := exists_lin_le_pow 214 (c := 1) one_pos
  set CB : ℕ := ⌈(⌈A⌉₊ : ℝ) + 7 + R + 23 * (30 * cq * J + 12)⌉₊ with hCB
  obtain ⟨k₃, hk₃⟩ := exists_pow_half_le (ε := δ / 4 / (16 * (((2 * CB + 1) ^ 2 : ℕ) : ℝ≥0∞)))
    (ENNReal.div_pos (ENNReal.div_pos hδ.ne' (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)).ne'
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)))
  refine ⟨max (max (max k₁ (4 * k₂ + 3)) (max k₃ (s₀L + s₀R))) (2 * ⌈A⌉₊ + 3),
    4 * J + 1 + Dbig, fun k m hk hm hm3 hyp => ?_⟩
  have hk1 : k₁ ≤ k := by omega
  have hk2 : 4 * k₂ + 3 ≤ k := by omega
  have hk3 : k₃ ≤ k := by omega
  have hk4 : s₀L + s₀R ≤ k := by omega
  have hk5 : 2 * ⌈A⌉₊ + 3 ≤ k := by omega
  obtain ⟨G, hG⟩ : ∃ G : GP, G = ⟨b, m₀, K, k, m, cq, 7 * k, M⟩ := ⟨_, rfl⟩
  have hGb : G.b = b := by rw [hG]
  have hGm₀ : G.m₀ = m₀ := by rw [hG]
  have hGK : G.Kc = K := by rw [hG]
  have hGk : G.k = k := by rw [hG]
  have hGm : G.m = m := by rw [hG]
  have hGcq : G.cq = cq := by rw [hG]
  have hGh : G.h₀ = 7 * G.k := by rw [hG]
  have hGM : G.M = M := by rw [hG]
  obtain ⟨H, hN1, hN3, hΛ, hA'l, hR'l, hNCl, hVJ, -⟩ := GP.scale_numerics (G := G) (J := J)
    (Dbig := Dbig) (k₂ := k₂) (A := A) (R := R) (ε := ε) (Lmax := Lmax) (aL := aL) (aR := aR)
    (by rw [hGb]; exact hb) (by rw [hGK]; exact hK0) (by rw [hGm₀]; exact hm₀)
    (by rw [hGcq]; omega) hGh hA hR hJ1 (by rw [hGk, hGm]; exact hm) (by rw [hGk, hGm]; exact hm3)
    (by rw [hGk]; exact hk2) hk₂ (by rw [hGm₀]) (by rw [hGk]; exact hk₁ k hk1)
    (by rw [hGK, hGM, hGcq]; exact hJ'2) (by rw [hGm₀]; exact hDb1) (by rw [hGcq]; exact hDb2)
  have hgrid : P {ω | ¬ G.gridGood J A R ω} ≤ δ / 4 := by
    refine (GP.measure_gridGood_compl_le hP (G := G) (by rw [hGM]; exact hNet)
      (by rw [hGcq]; exact hcq') (fun j _ _ => by simp only [GP.w]; exact Nat.one_le_two_pow)
      (fun j hj _ => by
        simp only [GP.V, GP.T]
        rw [hGcq]
        calc 2 * j ≤ 30 * (cq * j) + 12 := by rw [hcq]; nlinarith
          _ ≤ (30 * (cq * j) + 12) * 2 ^ (G.k - j) :=
            Nat.le_mul_of_pos_right _ (by positivity)) (fun j hj hj4 => ?_)).trans hJ'1
    have hcr := (hyp j (by omega) (by rw [hGm] at hj4; exact hj4)).le
    have e1 : G.w j = 2 ^ (k - j) := by simp [GP.w, hGk]
    have e2 : G.l j = 2 ^ (m - 4 * j - 1) := by simp [GP.l, hGm]
    rw [e1, e2, hGm₀, hGb, hGK]
    exact hcr
  have hhole := GP.scale_hole (G := G) hP (by rw [hGM]; exact hNet) (by rw [hGb]; exact hb) hGh
    (A := A) hR.le hJ1 (by rw [hGk, hGm]; exact hm) (by rw [hGk, hGm]; exact hm3)
    (CB := CB) (by rw [hGcq]; exact Nat.le_ceil _) hVJ hΛ (by rw [hGk]; exact hk₃ k hk3)
  obtain ⟨hDℕ, hnℕ⟩ := GP.scale_mesh (G := G) (J := J) (Dbig := Dbig) (A := A)
    (by rw [hGk, hGm]; exact hm) (by rw [hGk, hGm]; exact hm3) (by rw [hGk]; omega)
  have hsk : ∀ s₀ : ℕ, s₀ ≤ k → s₀ ≤ 2 ^ G.k := fun s₀ h => by
    rw [hGk]; exact h.trans (Nat.lt_two_pow_self).le
  have hfast : ∀ a, (a = aL ∨ a = aR) → ∀ c₁ ∈ Finset.Icc (-(NC : ℤ)) NC,
      ∀ c₂ ∈ Finset.Icc (-(NC : ℤ)) NC, P (G.fastAt J a A' R' ε c₁ c₂) ≤ δ₅ := by
    intro a ha c₁ h₁ c₂ h₂
    rcases ha with rfl | rfl
    · refine GP.measure_fastAt_le hP (s₀ := s₀L) (D₀ := D₀L) (fun s n h1 h2 h3 => ?_)
        (hsk _ (by omega)) (hDℕ _ (by omega)) hnℕ h₁ h₂
      rw [hGm₀, hGb]; exact h5L s n h1 h2 h3
    · refine GP.measure_fastAt_le hP (s₀ := s₀R) (D₀ := D₀R) (fun s n h1 h2 h3 => ?_)
        (hsk _ (by omega)) (hDℕ _ (by omega)) hnℕ h₁ h₂
      rw [hGm₀, hGb]; exact h5R s n h1 h2 h3
  have hfinal := GP.lemma8_bound H (by rw [hGm₀]; exact hm₀) hε hN1 hN3 hΛ hA'l
    (by positivity) (by rw [hGcq] at hR'l; exact hR'l) hNCl hgrid hhole hfast
  rw [hGm₀, hGb, hGm, hGk] at hfinal
  refine hfinal.trans (le_of_eq ?_)
  have e1 : (NP : ℝ≥0∞) * δ₅ = δ / 4 := ENNReal.mul_div_cancel hNP0 (ENNReal.natCast_ne_top _)
  rw [mul_add, e1]
  calc δ / 4 + δ / 4 + (δ / 4 + δ / 4) = 4 * (δ / 4) := by ring
    _ = δ := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

end AhlbergHoffman.R413
