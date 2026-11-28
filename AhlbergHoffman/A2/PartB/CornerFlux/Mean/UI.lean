/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Mean.Bounded

/-!
# The uniform `L^p` bound for the Busemann ratios
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The `L^{2+ε}` norms of `B(0, n z) / n` are bounded. -/
theorem busemann_ratio_eLpNorm_le
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) (B : Config → Cocycle)
    (hdom : ∀ᵐ ω ∂P, ∀ x y, |B ω x y| ≤ (passageTime ω x y : ℝ))
    (hmeas : ∀ x y, Measurable (fun ω => B ω x y)) (z : Vertex) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ n : ℕ, 0 < n →
      eLpNorm (fun ω => B ω 0 ((n : ℤ) • z) / (n : ℝ)) (ENNReal.ofReal (2 + ε)) P ≤ A := by
  obtain ⟨ε, hε, hm⟩ := hP.moment
  have hinv := hP.ergodic.1
  set q : ℝ≥0∞ := ENNReal.ofReal (2 + ε) with hqdef
  have hq1 : 1 ≤ q := by
    rw [hqdef, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨h1, h2⟩ := Mean.tn_unit_lt_top (P := P) hε hm
  set K : ℝ≥0∞ := max (Mean.tn q P (1, 0)) (Mean.tn q P (0, 1)) with hK
  have hKt : K ≠ ⊤ := (max_lt h1 h2).ne
  refine ⟨ε, hε, ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ≥0∞) * K,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hKt, fun n hn => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hf : AEStronglyMeasurable (fun ω => B ω 0 ((n : ℤ) • z) / (n : ℝ)) P :=
    ((hmeas 0 ((n : ℤ) • z)).div_const _).aestronglyMeasurable
  have hnorm : ∀ᵐ ω ∂P, ‖B ω 0 ((n : ℤ) • z) / (n : ℝ)‖ ≤
      ‖(n : ℝ)⁻¹ • (passageTime ω 0 ((n : ℤ) • z) : ℝ)‖ := by
    filter_upwards [hdom] with ω hω
    have := hω 0 ((n : ℤ) • z)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_div, abs_mul, abs_of_pos hnR,
      abs_of_nonneg (NNReal.coe_nonneg _), abs_inv, abs_of_pos hnR, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left this (inv_nonneg.2 hnR.le)
  have hle := Mean.tn_le hinv hq1 K (le_max_left _ _) (le_max_right _ _) ((n : ℤ) • z)
  have hnat : (((n : ℤ) • z).1.natAbs + ((n : ℤ) • z).2.natAbs : ℕ) =
      n * (z.1.natAbs + z.2.natAbs) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    ring
  have hbound : eLpNorm (fun ω => B ω 0 ((n : ℤ) • z) / (n : ℝ)) q P ≤
      ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ≥0∞) * K := by
    calc eLpNorm (fun ω => B ω 0 ((n : ℤ) • z) / (n : ℝ)) q P
        ≤ eLpNorm (fun ω => (n : ℝ)⁻¹ • (passageTime ω 0 ((n : ℤ) • z) : ℝ)) q P :=
          eLpNorm_mono_ae hf hnorm
      _ = ‖(n : ℝ)⁻¹‖ₑ * Mean.tn q P ((n : ℤ) • z) := by
          unfold Mean.tn
          exact eLpNorm_const_smul ((n : ℝ)⁻¹) (fun ω : Config => (passageTime ω 0 ((n : ℤ) • z) : ℝ)) q P
      _ ≤ (n : ℝ≥0∞)⁻¹ * (((n * (z.1.natAbs + z.2.natAbs) : ℕ) : ℝ≥0∞) * K) := by
          gcongr
          · rw [enorm_inv hnR.ne', Real.enorm_natCast]
          · rw [← hnat]; exact hle
      _ = ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ≥0∞) * K := by
          push_cast
          rw [mul_assoc (n : ℝ≥0∞), ← mul_assoc (n : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hn0 hnt, one_mul]
  exact hbound

end AhlbergHoffman.A2.PartB.CornerFlux
