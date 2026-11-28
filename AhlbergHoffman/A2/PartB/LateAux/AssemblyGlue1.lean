/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.AssemblySide

/-!
# Source claims at all box radii, narrow-cone case

The scale selection of the narrow-cone case of the late-witness lemma.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

theorem coord_le_of_norm_le (B : Plane ≃ₗᵢ[ℝ] Plane) (z : ℤ × ℤ) (t : Plane) {ρ : ℝ}
    (h : ‖B (toPlane z) - t‖ ≤ ρ) (j : Fin 2) : |(B (toPlane z)) j - t j| ≤ ρ := by
  have := Convex.abs_apply_le_norm (B (toPlane z) - t) j
  simpa using this.trans h

theorem sourceClaims_case1 {ω : Config} {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {C Pr : Config → Set (ℕ → ℤ × ℤ)} {A : Plane ≃ₗᵢ[ℝ] Plane}
    (hS : Setup ω (FL ω) (FU ω) A) (hc : CovData ω FL FU C Pr)
    (B : Plane ≃ₗᵢ[ℝ] Plane) (hB0 : ∀ p, (B p) 0 = (A p) 0) (hB1 : ∀ p, |(B p) 1| = |(A p) 1|)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) {m : ℕ}
    {H : ℕ → ℤ × ℤ} (hH : H ∈ rays ω 0) (hHfin : (badSet A c H).Finite)
    (hsup : ∀ᶠ n : ℕ in atTop, ∃ v : ℤ × ℤ, latticeShift v ω ∈ sourceEvent C Pr FL FU A c m ∧
      ‖B (toPlane v) - (n : ℝ) • (!₂[3 * c / 8, -3 / 2] : Plane)‖ ≤ (c / 8) * n)
    (R : ℕ) : SourceClaim ω (C ω) (Pr ω) (FL ω 0) (FU ω 0) H B R := by
  set mH : ℕ := (badSet A c H).ncard with hmH
  obtain ⟨N, hN⟩ := exists_nat_gt ((8 * R + 4 * m + 32) / c + 2 * (1 + c) * mH / c + 1)
  obtain ⟨n, ⟨v, hv, hvd⟩, hnN⟩ := (hsup.and (eventually_ge_atTop N)).exists
  have hnN' : (N : ℝ) ≤ n := by exact_mod_cast hnN
  have hA : 0 ≤ (8 * R + 4 * m + 32) / c := by positivity
  have hB' : 0 ≤ 2 * (1 + c) * mH / c := by positivity
  have hn1 : (8 * R + 4 * m + 32) / c < n := by linarith
  have hn2 : 2 * (1 + c) * mH / c < n := by linarith
  have hnpos : 0 < (n : ℝ) := by
    have : (0:ℝ) < 1 := one_pos
    linarith
  have hn1' : 2 * R + m + 8 ≤ c * n / 4 := by
    have := (div_lt_iff₀ hc0).mp hn1
    linarith only [this]
  have hn2' : (1 + c) * (mH : ℝ) < c * n / 2 := by
    have := (div_lt_iff₀ hc0).mp hn2
    linarith only [this]
  have e0 := coord_le_of_norm_le B v _ hvd 0
  have e1 := coord_le_of_norm_le B v _ hvd 1
  simp only [PiLp.smul_apply, smul_eq_mul] at e0 e1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  have a0 := abs_le.mp e0
  have a1 := abs_le.mp e1
  have hn18 : (c / 8) * n ≤ n / 16 := by
    linarith only [mul_le_mul_of_nonneg_right hc1 hnpos.le]
  exact source_case1 hS hc B hB0 hB1 hc0 hc1 hH hHfin hnpos hn1' hn2' hv
    ⟨by linarith only [a0.1], by linarith only [a0.2]⟩ (by linarith only [a1.2, hn18, hnpos])

end AhlbergHoffman.A2.PartB.Late
