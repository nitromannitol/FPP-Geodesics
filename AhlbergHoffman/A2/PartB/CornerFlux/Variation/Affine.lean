/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common

/-! # Affine filling of a complementary parameter interval -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Coordinatewise affine filling between two cocycles. -/
noncomputable def affineCocycle (s t : ℝ) (Bs Bt : Cocycle) (r : ℝ) : Cocycle :=
  fun x y => ((t - r) / (t - s)) * Bs x y + ((r - s) / (t - s)) * Bt x y

theorem affineCocycle_left {s t : ℝ} (hst : s < t) (Bs Bt : Cocycle) :
    affineCocycle s t Bs Bt s = Bs := by
  funext x y
  simp only [affineCocycle, sub_self, zero_div, zero_mul, add_zero,
    div_self (sub_ne_zero.mpr (ne_of_gt hst)), one_mul]

theorem affineCocycle_right {s t : ℝ} (hst : s < t) (Bs Bt : Cocycle) :
    affineCocycle s t Bs Bt t = Bt := by
  funext x y
  simp only [affineCocycle, sub_self, zero_div, zero_mul, zero_add,
    div_self (sub_ne_zero.mpr (ne_of_gt hst)), one_mul]

/-- Additivity is preserved by affine filling. -/
theorem additive_affineCocycle {s t : ℝ} {Bs Bt : Cocycle}
    (hs : Additive Bs) (ht : Additive Bt) (r : ℝ) :
    Additive (affineCocycle s t Bs Bt r) := by
  intro x y z
  simp only [affineCocycle, hs x y z, ht x y z]
  ring

/-- Domination is preserved on the whole closed filling interval. -/
theorem dominated_affineCocycle {ω : Config} {s t : ℝ} (hst : s < t)
    {Bs Bt : Cocycle} (hs : IsDominated ω Bs) (ht : IsDominated ω Bt)
    {r : ℝ} (hr : r ∈ Set.Icc s t) :
    IsDominated ω (affineCocycle s t Bs Bt r) := by
  have ha : 0 ≤ (t - r) / (t - s) := div_nonneg (sub_nonneg.mpr hr.2) (le_of_lt (sub_pos.mpr hst))
  have hb : 0 ≤ (r - s) / (t - s) := div_nonneg (sub_nonneg.mpr hr.1) (le_of_lt (sub_pos.mpr hst))
  have hab : (t - r) / (t - s) + (r - s) / (t - s) = 1 := by
    rw [← add_div, show t - r + (r - s) = t - s by ring,
      div_self (sub_ne_zero.mpr (ne_of_gt hst))]
  intro x y
  calc
    |affineCocycle s t Bs Bt r x y| ≤
        |((t - r) / (t - s)) * Bs x y| + |((r - s) / (t - s)) * Bt x y| := abs_add_le _ _
    _ = ((t - r) / (t - s)) * |Bs x y| + ((r - s) / (t - s)) * |Bt x y| := by
      rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg hb]
    _ ≤ ((t - r) / (t - s)) * (passageTime ω x y : ℝ) +
        ((r - s) / (t - s)) * (passageTime ω x y : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (hs x y) ha)
        (mul_le_mul_of_nonneg_left (ht x y) hb)
    _ = (passageTime ω x y : ℝ) := by rw [← add_mul, hab, one_mul]

end AhlbergHoffman.A2.PartB.CornerFlux
