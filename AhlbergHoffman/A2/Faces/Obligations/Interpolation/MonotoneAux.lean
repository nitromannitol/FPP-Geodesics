/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Auxiliary facts for the monotone differences of bond interpolations

Elementary facts on `bondPath` used by `stepFn_sub_monotone`: the Lipschitz bound of one interpolation,
the monotone or antitone shape of a difference of two interpolations on a common bond, and the total
variation of a monotone or antitone Lipschitz function on `[0, 1]`.
-/

public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.Faces

/-- One bond interpolation is `D`-Lipschitz in the step parameter. -/
theorem monotoneAux_abs_bondPath_sub_le {a b D : ℝ} (hD : 0 ≤ D) (s t : ℝ) :
    |bondPath a b D t - bondPath a b D s| ≤ D * |t - s| := by
  unfold bondPath
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have : a - t * D - (a - s * D) = -(D * (t - s)) := by ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg hD]
  · have : b + t * D - D - (b + s * D - D) = D * (t - s) := by ring
    rw [this, abs_mul, abs_of_nonneg hD]

/-- The difference of two bond interpolations on a common bond is monotone or antitone. -/
theorem monotoneAux_bondPath_sub_monotone_or_antitone (a b c d : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    Monotone (fun t : ℝ => bondPath a b D t - bondPath c d D t) ∨
      Antitone (fun t : ℝ => bondPath a b D t - bondPath c d D t) := by
  rcases le_total (a - b) (c - d) with h | h
  · left
    intro s t hst
    have hm := mul_nonneg (sub_nonneg.2 hst) hD
    simp only [bondPath, max_def]
    split_ifs <;> nlinarith
  · right
    intro s t hst
    have hm := mul_nonneg (sub_nonneg.2 hst) hD
    simp only [bondPath, max_def]
    split_ifs <;> nlinarith

/-- The total variation on `[0, 1]` of a monotone or antitone Lipschitz function is the absolute value
of its endpoint difference. -/
theorem monotoneAux_integral_abs_deriv {h : ℝ → ℝ} {K : NNReal} (hK : LipschitzWith K h)
    (hm : Monotone h ∨ Antitone h) :
    (∫ t in (0 : ℝ)..1, |deriv h t|) = |h 1 - h 0| := by
  have hAC : AbsolutelyContinuousOnInterval h 0 1 :=
    (hK.lipschitzOnWith (s := uIcc (0 : ℝ) 1)).absolutelyContinuousOnInterval
  have hftc := hAC.integral_deriv_eq_sub
  rcases hm with hm | hm
  · have h1 : h 0 ≤ h 1 := hm zero_le_one
    have : (fun t => |deriv h t|) = fun t => deriv h t :=
      funext fun t => abs_of_nonneg hm.deriv_nonneg
    rw [this, hftc, abs_of_nonneg (sub_nonneg.2 h1)]
  · have h1 : h 1 ≤ h 0 := hm zero_le_one
    have : (fun t => |deriv h t|) = fun t => -deriv h t :=
      funext fun t => abs_of_nonpos hm.deriv_nonpos
    rw [this, intervalIntegral.integral_neg, hftc, abs_of_nonpos (sub_nonpos.2 h1), neg_sub]

end AhlbergHoffman.A2.Faces
