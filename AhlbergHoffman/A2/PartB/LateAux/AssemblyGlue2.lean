/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.AssemblyGlue1

/-!
# Source claims at all box radii, diamond case

The scale selection of the diamond case of the late-witness lemma.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

theorem exists_norm_bound_of_finite_bad (A : Plane ≃ₗᵢ[ℝ] Plane) (B : Plane ≃ₗᵢ[ℝ] Plane)
    (hB0 : ∀ p, (B p) 0 = (A p) 0) (hB1 : ∀ p, |(B p) 1| = |(A p) 1|)
    {H : ℕ → ℤ × ℤ} (hfin : (badSet A (-1 / 2) H).Finite) :
    ∃ N : ℝ, ∀ i, N ≤ ‖toPlane (H i)‖ →
      -(1 / 2 : ℝ) * |(B (toPlane (H i))) 1| ≤ (B (toPlane (H i))) 0 := by
  obtain ⟨b, hb⟩ := (hfin.image fun i => ‖toPlane (H i)‖).bddAbove
  refine ⟨b + 1, fun i hi => ?_⟩
  by_contra hcon
  push Not at hcon
  have : i ∈ badSet A (-1 / 2) H := by
    simp only [badSet, mem_ofPred_eq]
    rw [hB0, hB1] at hcon
    linarith
  have := hb ⟨i, this, rfl⟩
  linarith

theorem sourceClaims_case2 {ω : Config} {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {C Pr : Config → Set (ℕ → ℤ × ℤ)} {A : Plane ≃ₗᵢ[ℝ] Plane}
    (hS : Setup ω (FL ω) (FU ω) A) (hc : CovData ω FL FU C Pr)
    (B : Plane ≃ₗᵢ[ℝ] Plane) (hB0 : ∀ p, (B p) 0 = (A p) 0) (hB1 : ∀ p, |(B p) 1| = |(A p) 1|)
    {c ε : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {m : ℕ}
    {H : ℕ → ℤ × ℤ} (hHfin : (badSet A (-1 / 2) H).Finite)
    (hsup : ∀ᶠ n : ℕ in atTop, ∃ v : ℤ × ℤ,
      latticeShift v ω ∈ sourceEvent C Pr FL FU A (-c) m ∧
      ‖B (toPlane v) - (n : ℝ) • (!₂[c / 4 + ε / 2, -1 / 4] : Plane)‖ ≤ (ε / 12) * n)
    (hexcl : ∀ᶠ n : ℕ in atTop, (range H ∩ diamondTarget B ε n).Nonempty →
      Disjoint (range H) (diamondAnnulus B c ε n))
    (hvis : ∀ N : ℕ, ∃ n ≥ N, (range H ∩ diamondTarget B ε n).Nonempty) (R : ℕ) :
    SourceClaim ω (C ω) (Pr ω) (FL ω 0) (FU ω 0) H B R := by
  obtain ⟨N0, hN0⟩ := exists_norm_bound_of_finite_bad A B hB0 hB1 hHfin
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hsup.and hexcl)
  obtain ⟨T2, hT2⟩ := exists_nat_gt (max (100 / ε) (max (2 * N0)
    (3 * ((1 + c) * (m + 2) + 2 * (1 + c) * R + 10) / ε)))
  obtain ⟨n, hnge, hnonempty⟩ := hvis (max T T2)
  obtain ⟨⟨v, hv, hvd⟩, hex⟩ := hT n (le_trans (le_max_left _ _) hnge)
  have hnT2 : (T2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hnge
  have hnbig : max (100 / ε) (max (2 * N0) (3 * ((1 + c) * (m + 2) + 2 * (1 + c) * R + 10) / ε)) < n :=
    lt_of_lt_of_le hT2 hnT2
  have hn1 : 100 / ε < n := lt_of_le_of_lt (le_max_left _ _) hnbig
  have hn2 : 2 * N0 < n := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hnbig
  have hn3 : 3 * ((1 + c) * (m + 2) + 2 * (1 + c) * R + 10) / ε < n :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hnbig
  have hscale : 100 ≤ ε * n := by
    have := (div_lt_iff₀ hε0).mp hn1
    linarith only [this]
  have hmR : (1 + c) * (m + 2) + 2 * (1 + c) * R + 10 < ε * n / 3 := by
    have := (div_lt_iff₀ hε0).mp hn3
    linarith only [this]
  have hnpos : (0 : ℝ) < n := lt_of_not_ge fun h => by linarith only [hscale, mul_le_mul_of_nonneg_left h hε0.le]
  have e0 := coord_le_of_norm_le B v _ hvd 0
  have e1 := coord_le_of_norm_le B v _ hvd 1
  simp only [PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at e0 e1
  have a0 := abs_le.mp e0
  have a1 := abs_le.mp e1
  set s := (B (toPlane v)) 1 with hs
  set r := (B (toPlane v)) 0 with hr
  have hεn : ε * n ≤ n / 1000 := by linarith only [mul_le_mul_of_nonneg_right hε1 hnpos.le]
  have hρ : ε / 12 * n ≤ n / 12000 := by linarith only [hεn]
  have hs0 : s ≤ -(n : ℝ) / 5 := by linarith only [a1.2, hρ, hεn, hnpos]
  have hs1 : -3 * (n : ℝ) / 10 ≤ s := by linarith only [a1.1, hρ, hεn, hnpos]
  have habs : |s| = -s := abs_of_neg (by linarith)
  have hcs1 := mul_le_mul_of_nonneg_left a1.1 hc0.le
  have hcs2 := mul_le_mul_of_nonneg_left a1.2 hc0.le
  have hcn : c * (ε / 12 * n) ≤ (1 / 2) * (ε / 12 * n) :=
    mul_le_mul_of_nonneg_right hc1 (by positivity)
  have hvr1 : ε * n / 3 ≤ r - c * |s| := by rw [habs]; linarith only [a0.1, hcs1, hcn, hscale]
  have hvr2 : r - c * |s| ≤ 2 * ε * n / 3 := by rw [habs]; linarith only [a0.2, hcs2, hcn, hscale]
  exact source_case2 hS hc B hB0 hB1 hc0 hc1 hε0 hε1 (N := N0) (fun i hi => hN0 i hi)
    (R := R) (n := n) hscale (by linarith) (hex hnonempty) hmR hv ⟨hs1, hs0⟩ ⟨hvr1, hvr2⟩

end AhlbergHoffman.A2.PartB.Late
