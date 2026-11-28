/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The truncation argument of the remainder

Pure real/`ℝ≥0∞` lemmas: the splitting `min (ε, Y) ≤ min (ε, M + c) + (Y - M - c)⁺`, and the passage from
a truncated bound `≤ q⁻¹ (I_m(M) + tail(M))` to convergence to zero.
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartD

theorem truncSplit_bound {ι : Type*} {s : Finset ι} (y : ι → ℝ) {ρ ε c M : ℝ}
    (hs : (s.card : ℝ) ≠ 0) (hε : |ρ| ≤ ε)
    (hY : |ρ| ≤ (s.card : ℝ)⁻¹ * ∑ k ∈ s, y k + c) :
    |ρ| ≤ min ε (M + c) + (s.card : ℝ)⁻¹ * ∑ k ∈ s, max (y k - M) 0 := by
  have hcpos : (0 : ℝ) < s.card := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hs)
  have h1 : ∑ k ∈ s, y k ≤ ∑ k ∈ s, max (y k - M) 0 + (s.card : ℝ) * M := by
    calc ∑ k ∈ s, y k ≤ ∑ k ∈ s, (max (y k - M) 0 + M) :=
          Finset.sum_le_sum fun k _ => by
            have := le_max_left (y k - M) 0
            linarith
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have h2 : (s.card : ℝ)⁻¹ * ∑ k ∈ s, y k ≤
      (s.card : ℝ)⁻¹ * ∑ k ∈ s, max (y k - M) 0 + M := by
    have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hcpos.le)
    calc _ ≤ _ := this
      _ = _ := by field_simp
  have ht : 0 ≤ (s.card : ℝ)⁻¹ * ∑ k ∈ s, max (y k - M) 0 :=
    mul_nonneg (inv_nonneg.2 hcpos.le) (Finset.sum_nonneg fun k _ => le_max_right _ _)
  rcases le_total ε (M + c) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

theorem tendsto_zero_of_trunc {d : ℕ → ℝ} {qs : ℝ} (hqs : 0 < qs) (I : ℕ → ℝ → ℝ≥0∞)
    (tail : ℝ → ℝ≥0∞) (hI : ∀ M, Tendsto (fun m => I m M) atTop (𝓝 0))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, tail M ≤ ENNReal.ofReal ε)
    (hd : ∀ M, ∀ᶠ m in atTop, ENNReal.ofReal |d m| ≤ (ENNReal.ofReal qs)⁻¹ * (I m M + tail M)) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨M, hM⟩ := htail (qs * (η / 4)) (by positivity)
  have hIM : ∀ᶠ m in atTop, I m M ≤ ENNReal.ofReal (qs * (η / 4)) := by
    have := (hI M).eventually_lt_const (ENNReal.ofReal_pos.2 (by positivity : 0 < qs * (η / 4)))
    exact this.mono fun m hm => hm.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hIM.and (hd M))
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨h1, h2⟩ := hN m hm
  have h3 : ENNReal.ofReal |d m| ≤ ENNReal.ofReal (η / 4 + η / 4) := by
    refine h2.trans ?_
    calc (ENNReal.ofReal qs)⁻¹ * (I m M + tail M)
        ≤ (ENNReal.ofReal qs)⁻¹ * (ENNReal.ofReal (qs * (η / 4)) + ENNReal.ofReal (qs * (η / 4))) :=
          mul_le_mul' le_rfl (add_le_add h1 hM)
      _ = ENNReal.ofReal (η / 4 + η / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add,
            ENNReal.ofReal_mul hqs.le, ← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hqs).ne' ENNReal.ofReal_ne_top, one_mul]
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  rw [Real.dist_eq, sub_zero]
  linarith

end AhlbergHoffman.A2.PartD
