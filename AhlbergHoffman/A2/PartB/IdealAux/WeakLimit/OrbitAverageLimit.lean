/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.OrbitAverage

/-!
# Vanishing boundary error for square averages

For each fixed lattice shift, the relative size of the translated square boundary tends to zero.
-/

@[expose] public section

open Filter
open scoped Topology
open scoped ENNReal

namespace AhlbergHoffman.A2.PartB.Ideal

private theorem neg_natAbs_le_int (x : ℤ) : -(x.natAbs : ℤ) ≤ x := by
  have h := Int.le_natAbs (a := -x)
  simpa using (neg_le_neg h)

/-- The translated-square boundary fraction vanishes for every fixed translation. -/
theorem tendsto_translatedWeakSquare_boundary_fraction (v : WeakVertex) :
    Tendsto (fun n =>
      ((translatedWeakSquare v n \ weakSquare n).card : ℝ≥0∞) /
        (weakSquare n).card) atTop (𝓝 0) := by
  let k : ℕ := max v.1.natAbs v.2.natAbs
  let C : ℕ := 4 * k + 4 * k * k
  have hv₁lo : -(k : ℤ) ≤ v.1 := by
    have h₁ : (v.1.natAbs : ℤ) ≤ k := by
      exact_mod_cast (Nat.le_max_left v.1.natAbs v.2.natAbs)
    exact (neg_le_neg h₁).trans (neg_natAbs_le_int v.1)
  have hv₁hi : v.1 ≤ (k : ℤ) := by
    have h₁ : (v.1.natAbs : ℤ) ≤ k := by
      exact_mod_cast (Nat.le_max_left v.1.natAbs v.2.natAbs)
    exact (Int.le_natAbs (a := v.1)).trans h₁
  have hv₂lo : -(k : ℤ) ≤ v.2 := by
    have h₂ : (v.2.natAbs : ℤ) ≤ k := by
      exact_mod_cast (Nat.le_max_right v.1.natAbs v.2.natAbs)
    exact (neg_le_neg h₂).trans (neg_natAbs_le_int v.2)
  have hv₂hi : v.2 ≤ (k : ℤ) := by
    have h₂ : (v.2.natAbs : ℤ) ≤ k := by
      exact_mod_cast (Nat.le_max_right v.1.natAbs v.2.natAbs)
    exact (Int.le_natAbs (a := v.2)).trans h₂
  have hindex : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := by
    have hdom : (fun n : ℕ => n) ≤ᶠ[atTop] fun n => 2 * n + 1 := by
      filter_upwards [] with n
      omega
    exact Filter.tendsto_atTop_mono' atTop hdom tendsto_id
  have hinv : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp hindex
  have hupper : Tendsto (fun n : ℕ => (C : ℝ≥0∞) /
      ((2 * n + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
    have hmul := ENNReal.Tendsto.const_mul hinv
      (Or.inr (ENNReal.natCast_ne_top C))
    simpa [div_eq_mul_inv] using hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have hcount := card_translatedWeakSquare_sdiff_le hn hv₁lo hv₁hi hv₂lo hv₂hi |>.1
  have htwo : 1 ≤ 2 * n + 1 := by omega
  have hpolyEq :
      (2 * n + 1) ^ 2 + (4 * k * (2 * n + 1) + 4 * k * k) =
        (2 * (n + k) + 1) ^ 2 := by
    ring
  have hpoly :
      (2 * (n + k) + 1) ^ 2 - (2 * n + 1) ^ 2 ≤ C * (2 * n + 1) := by
    have hdiff :
        (2 * (n + k) + 1) ^ 2 - (2 * n + 1) ^ 2 =
          4 * k * (2 * n + 1) + 4 * k * k := by
      omega
    have hkk : 4 * k * k ≤ 4 * k * k * (2 * n + 1) := by
      calc
        4 * k * k = 4 * k * k * 1 := by simp
        _ ≤ 4 * k * k * (2 * n + 1) := Nat.mul_le_mul_left _ htwo
    rw [hdiff]
    dsimp [C]
    rw [Nat.add_mul]
    exact Nat.add_le_add_left hkk _
  have hnum : (translatedWeakSquare v n \ weakSquare n).card ≤ C * (2 * n + 1) :=
    hcount.trans (by rw [card_weakSquare, card_weakSquare]; exact hpoly)
  have hnumCast :
      ((translatedWeakSquare v n \ weakSquare n).card : ℝ≥0∞) ≤
        ((C * (2 * n + 1) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hnum
  have hx0 : ((2 * n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hxtop : ((2 * n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hx0' : 2 * (n : ℝ≥0∞) + 1 ≠ 0 := by positivity
  have hxtop' : 2 * (n : ℝ≥0∞) + 1 ≠ ∞ := by
    simpa [Nat.cast_add, Nat.cast_mul] using hxtop
  calc
    ((translatedWeakSquare v n \ weakSquare n).card : ℝ≥0∞) /
        (weakSquare n).card ≤
        ((C * (2 * n + 1) : ℕ) : ℝ≥0∞) / (weakSquare n).card :=
      ENNReal.div_le_div_right hnumCast _
    _ = (C : ℝ≥0∞) / ((2 * n + 1 : ℕ) : ℝ≥0∞) := by
      rw [card_weakSquare]
      push_cast
      rw [pow_two]
      exact ENNReal.mul_div_mul_right _ _ hx0' hxtop'

end AhlbergHoffman.A2.PartB.Ideal
