/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Obligations.Interpolation.MonotoneAux
public import AhlbergHoffman.A2.Faces.Obligations.Interpolation.PartsClosedWalkAux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Auxiliary steps for the comparison of a closed integral with the polygon integral

One step of the comparison: for two bond interpolations `F, G` on a bond of length `D`
and the linear interpolants `ℓ_u, ℓ_v` of nearby endpoint values, the integral `∫₀¹ F G'` differs from the
polygon integral `∫₀¹ ℓ_u ℓ_v'` by the boundary term `u y (g y - v y) - u x (g x - v x)` up to at most
`(D + δ + M)(D + M)`.

* `polygonAux_abs_bondPath_sub_affine_le`: an interpolation is within `D + δ + M` of the linear
  interpolant of nearby endpoint values;
* `polygonAux_bond_error_le`: the error of one step, after integration by parts;
* `polygonAux_sum_telescope`: the boundary terms telescope around a closed list;
* `polygonAux_abs_list_sum_le`: the triangle inequality for a list sum;
* `polygonAux_sum_map_sub`: a list sum of differences.
-/

public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.Faces

/-- An interpolation is within `D + δ + M` of the linear interpolant of nearby endpoint values. -/
theorem polygonAux_abs_bondPath_sub_affine_le {a b D ux uy δ M t : ℝ} (hD : 0 ≤ D)
    (ha : |a - b| ≤ D) (hδ : |a - ux| ≤ δ) (hu : |uy - ux| ≤ M) (ht : t ∈ Icc (0 : ℝ) 1) :
    |bondPath a b D t - (ux + t * (uy - ux))| ≤ D + δ + M := by
  obtain ⟨ht0, ht1⟩ := ht
  have h1 := monotoneAux_abs_bondPath_sub_le (a := a) (b := b) hD 0 t
  rw [bondPath_zero ha, sub_zero, abs_of_nonneg ht0] at h1
  have h2 : D * t ≤ D := by nlinarith
  have h3 : |t * (uy - ux)| ≤ M := by
    rw [abs_mul, abs_of_nonneg ht0]
    calc t * |uy - ux| ≤ 1 * |uy - ux| := by gcongr
      _ ≤ M := by linarith
  have e : bondPath a b D t - (ux + t * (uy - ux)) =
      (bondPath a b D t - a) + (a - ux) + -(t * (uy - ux)) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg]
  linarith

/-- The error of one step: the integral `∫₀¹ F G'` of two bond interpolations differs from the polygon
integral `u x (v y - v x) + (u y - u x)(v y - v x)/2` of the linear interpolants, corrected by the boundary
term `u y (g y - v y) - u x (g x - v x)`, by at most `(D + δ + M)(D + M)`. -/
theorem polygonAux_bond_error_le {a b c d D ux uy vx vy δ M : ℝ} (hD : 0 ≤ D)
    (ha : |a - b| ≤ D) (hc : |c - d| ≤ D) (hδa : |a - ux| ≤ δ) (hδc : |c - vx| ≤ δ)
    (hu : |uy - ux| ≤ M) (hv : |vy - vx| ≤ M) :
    |(∫ t in (0 : ℝ)..1, bondPath a b D t * deriv (bondPath c d D) t) -
        (ux * (vy - vx) + (uy - ux) * (vy - vx) / 2) - (uy * (d - vy) - ux * (c - vx))| ≤
      (D + δ + M) * (D + M) := by
  have hLF : LipschitzWith ‖D‖₊ (bondPath a b D) := bondParts_lipschitz a b D
  have hLG : LipschitzWith ‖D‖₊ (bondPath c d D) := bondParts_lipschitz c d D
  have hDn : ((‖D‖₊ : NNReal) : ℝ) = D := by simp [abs_of_nonneg hD]
  have hFc : Continuous (bondPath a b D) := hLF.continuous
  have hGc : Continuous (bondPath c d D) := hLG.continuous
  have hGac : AbsolutelyContinuousOnInterval (bondPath c d D) 0 1 :=
    (hLG.lipschitzOnWith (s := uIcc (0 : ℝ) 1)).absolutelyContinuousOnInterval
  have hluc : Continuous fun t : ℝ => ux + t * (uy - ux) := by fun_prop
  have hlvc : Continuous fun t : ℝ => vx + t * (vy - vx) := by fun_prop
  have hluac : AbsolutelyContinuousOnInterval (fun t : ℝ => ux + t * (uy - ux)) 0 1 :=
    ContDiffOn.absolutelyContinuousOnInterval
      (contDiff_const.add (contDiff_id.mul contDiff_const) :
        ContDiff ℝ 1 fun t : ℝ => ux + t * (uy - ux)).contDiffOn
  have hlud : ∀ t : ℝ, deriv (fun t : ℝ => ux + t * (uy - ux)) t = uy - ux := by
    intro t
    have h : HasDerivAt (fun t : ℝ => ux + t * (uy - ux)) (uy - ux) t := by
      simpa using ((hasDerivAt_id t).mul_const (uy - ux)).const_add ux
    exact h.deriv
  have hDG : ∀ t, |deriv (bondPath c d D) t| ≤ D := fun t => by
    have := norm_deriv_le_of_lipschitz hLG (x₀ := t)
    simpa [hDn] using this
  have hG0 : bondPath c d D 0 = c := bondPath_zero hc
  have hG1 : bondPath c d D 1 = d := bondPath_one hc
  have hFpt : ∀ t ∈ Icc (0 : ℝ) 1,
      |bondPath a b D t - (ux + t * (uy - ux))| ≤ D + δ + M := fun t ht =>
    polygonAux_abs_bondPath_sub_affine_le hD ha hδa hu ht
  have hGpt : ∀ t ∈ Icc (0 : ℝ) 1,
      |bondPath c d D t - (vx + t * (vy - vx))| ≤ D + δ + M := fun t ht =>
    polygonAux_abs_bondPath_sub_affine_le hD hc hδc hv ht
  -- the first part: `∫ (F - ℓ_u) G'`
  have hA : |∫ t in (0 : ℝ)..1, (bondPath a b D t - (ux + t * (uy - ux))) *
      deriv (bondPath c d D) t| ≤ (D + δ + M) * D := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := (D + δ + M) * D)
      (f := fun t => (bondPath a b D t - (ux + t * (uy - ux))) * deriv (bondPath c d D) t)
      (fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at ht
          exact ⟨ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hFpt t ht') (hDG t) (abs_nonneg _)
          ((abs_nonneg _).trans (hFpt t ht')))
    simpa using this
  -- the second part: `∫ (G - ℓ_v)`
  have hI : |∫ t in (0 : ℝ)..1, (bondPath c d D t - (vx + t * (vy - vx)))| ≤ D + δ + M := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := D + δ + M)
      (f := fun t => bondPath c d D t - (vx + t * (vy - vx)))
      (fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at ht
          exact ⟨ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs]
        exact hGpt t ht')
    simpa using this
  -- integration by parts
  have hibp := hluac.integral_mul_deriv_eq_deriv_mul hGac
  simp only [hlud, hG0, hG1] at hibp
  rw [intervalIntegral.integral_const_mul] at hibp
  have hint1 : IntervalIntegrable (fun t => (bondPath a b D t - (ux + t * (uy - ux))) *
      deriv (bondPath c d D) t) MeasureTheory.volume 0 1 :=
    bondParts_intervalIntegrable_mul_deriv (hFc.sub hluc) hLG 0 1
  have hint2 : IntervalIntegrable (fun t => (ux + t * (uy - ux)) *
      deriv (bondPath c d D) t) MeasureTheory.volume 0 1 :=
    bondParts_intervalIntegrable_mul_deriv hluc hLG 0 1
  have hsplit : (∫ t in (0 : ℝ)..1, bondPath a b D t * deriv (bondPath c d D) t) =
      (∫ t in (0 : ℝ)..1, (bondPath a b D t - (ux + t * (uy - ux))) *
        deriv (bondPath c d D) t) +
      ∫ t in (0 : ℝ)..1, (ux + t * (uy - ux)) * deriv (bondPath c d D) t := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    congr 1
    funext t
    ring
  have hIsplit : (∫ t in (0 : ℝ)..1, (bondPath c d D t - (vx + t * (vy - vx)))) =
      (∫ t in (0 : ℝ)..1, bondPath c d D t) - (vx + (vy - vx) / 2) := by
    rw [intervalIntegral.integral_sub (hGc.intervalIntegrable 0 1) (hlvc.intervalIntegrable 0 1),
      intervalIntegral.integral_add (f := fun _ => vx) (g := fun t => t * (vy - vx))
        (continuous_const.intervalIntegrable 0 1)
        ((continuous_id.mul continuous_const).intervalIntegrable 0 1),
      intervalIntegral.integral_mul_const]
    simp [integral_id]
    ring
  set A := ∫ t in (0 : ℝ)..1, (bondPath a b D t - (ux + t * (uy - ux))) *
    deriv (bondPath c d D) t with hAdef
  set I := ∫ t in (0 : ℝ)..1, (bondPath c d D t - (vx + t * (vy - vx))) with hIdef
  set J := ∫ t in (0 : ℝ)..1, bondPath c d D t with hJdef
  have hkey : (∫ t in (0 : ℝ)..1, bondPath a b D t * deriv (bondPath c d D) t) -
        (ux * (vy - vx) + (uy - ux) * (vy - vx) / 2) - (uy * (d - vy) - ux * (c - vx)) =
      A - (uy - ux) * I := by
    rw [hsplit, hibp, hIsplit]
    ring
  rw [hkey]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hu
  calc |A - (uy - ux) * I| ≤ |A| + |uy - ux| * |I| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ (D + δ + M) * D + M * (D + δ + M) := by
        exact add_le_add hA (mul_le_mul hu hI (abs_nonneg _) hM0)
    _ = (D + δ + M) * (D + M) := by ring

/-- The boundary terms telescope around a closed list. -/
theorem polygonAux_sum_telescope (φ : ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) :
    ((W.zip (W.rotate 1)).map fun p => φ p.2 - φ p.1).sum = 0 := by
  have hfst : (W.zip (W.rotate 1)).map Prod.fst = W := List.map_fst_zip (by simp)
  have hsnd : (W.zip (W.rotate 1)).map Prod.snd = W.rotate 1 := List.map_snd_zip (by simp)
  have hperm : ((W.rotate 1).map φ).sum = (W.map φ).sum :=
    ((List.rotate_perm W 1).map φ).sum_eq
  have h2 : ((W.zip (W.rotate 1)).map fun p => φ p.2) = (W.rotate 1).map φ := by
    have := congrArg (List.map φ) hsnd
    rw [List.map_map] at this
    exact this
  have h1 : ((W.zip (W.rotate 1)).map fun p => φ p.1) = W.map φ := by
    have := congrArg (List.map φ) hfst
    rw [List.map_map] at this
    exact this
  have key : ((W.zip (W.rotate 1)).map fun p => φ p.2).sum =
      ((W.zip (W.rotate 1)).map fun p => φ p.2 - φ p.1).sum +
        ((W.zip (W.rotate 1)).map fun p => φ p.1).sum := by
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    ring
  rw [h1, h2, hperm] at key
  linarith

/-- The triangle inequality for a list sum. -/
theorem polygonAux_abs_list_sum_le {α : Type*} (l : List α) (h k : α → ℝ)
    (hk : ∀ p ∈ l, |h p| ≤ k p) : |(l.map h).sum| ≤ (l.map k).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans
      (add_le_add (hk a (by simp)) (ih fun p hp => hk p (by simp [hp])))

/-- A list sum of differences is the difference of the list sums. -/
theorem polygonAux_sum_map_sub {α : Type*} (l : List α) (h k : α → ℝ) :
    (l.map fun p => h p - k p).sum = (l.map h).sum - (l.map k).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

end AhlbergHoffman.A2.Faces
