/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Interpolation.Monotone
public import AhlbergHoffman.A2.Faces.Obligations.Area.BondBoundAux

/-!
# The step bound
Part II, Section 5.2 and (5.7) (the absolute step contribution is at most 4[R + 2S]S; eq:class-product).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The step bound** (Part II, Section 5.2). On one step `xy` with projected step `x'y'`, with `S` the
sum of the two passage times, `R` bounding the range of the initial differences `F_i x - F_i x'`, and `V₁, V₂`
bounding the cyclic variations of the increments on the two steps, the contribution of the step to the finite
identity is at most `(R + 2 S)(V₁ + V₂)` in absolute value, whatever the finite family. -/
theorem abs_sum_integral_bond_le (ω : Config) {m : ℕ} (hm : 0 < m) (F : Fin m → ℤ × ℤ → ℝ)
    (x y x' y' : ℤ × ℤ)
    (hdom : ∀ i, |F i x - F i y| ≤ (passageTime ω x y : ℝ) ∧
      |F i x' - F i y'| ≤ (passageTime ω x' y' : ℝ))
    (R V₁ V₂ : ℝ) (hR : ∀ i j, (F i x - F i x') - (F j x - F j x') ≤ R)
    (hV₁ : ∑ i : Fin m, |(F (finRotate m i) y - F (finRotate m i) x) - (F i y - F i x)| ≤ V₁)
    (hV₂ : ∑ i : Fin m,
      |(F (finRotate m i) y' - F (finRotate m i) x') - (F i y' - F i x')| ≤ V₂) :
    |∑ i : Fin m, ∫ t in (0 : ℝ)..1,
        (stepFn ω (F i) x y t - stepFn ω (F i) x' y' t) *
          deriv (fun t : ℝ =>
            (stepFn ω (F (finRotate m i)) x y t + stepFn ω (F (finRotate m i)) x' y' t -
              (stepFn ω (F ((finRotate m).symm i)) x y t +
                stepFn ω (F ((finRotate m).symm i)) x' y' t)) / 2) t| ≤
      (R + 2 * ((passageTime ω x y : ℝ) + (passageTime ω x' y' : ℝ))) * (V₁ + V₂) := by
  classical
  have hD : (0 : ℝ) ≤ (passageTime ω x y : ℝ) := NNReal.coe_nonneg _
  have hD' : (0 : ℝ) ≤ (passageTime ω x' y' : ℝ) := NNReal.coe_nonneg _
  have hlipU : ∀ i, LipschitzWith ‖(passageTime ω x y : ℝ)‖₊ (stepFn ω (F i) x y) := fun i =>
    bondParts_lipschitz (F i x) (F i y) (passageTime ω x y : ℝ)
  have hlipV : ∀ i, LipschitzWith ‖(passageTime ω x' y' : ℝ)‖₊ (stepFn ω (F i) x' y') := fun i =>
    bondParts_lipschitz (F i x') (F i y') (passageTime ω x' y' : ℝ)
  -- each interpolation moves by at most the bond length from its initial value
  have hU0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      |stepFn ω (F i) x y t - F i x| ≤ (passageTime ω x y : ℝ) := fun i t ht => by
    have h := (stepFn_sub_monotone ω (F i) (F i) x y (hdom i).1 (hdom i).1).2.2 0 t
    rw [stepFn_zero (hdom i).1, sub_zero, abs_of_nonneg ht.1] at h
    calc |stepFn ω (F i) x y t - F i x| ≤ (passageTime ω x y : ℝ) * t := h
      _ ≤ (passageTime ω x y : ℝ) * 1 := mul_le_mul_of_nonneg_left ht.2 hD
      _ = (passageTime ω x y : ℝ) := mul_one _
  have hV0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      |stepFn ω (F i) x' y' t - F i x'| ≤ (passageTime ω x' y' : ℝ) := fun i t ht => by
    have h := (stepFn_sub_monotone ω (F i) (F i) x' y' (hdom i).2 (hdom i).2).2.2 0 t
    rw [stepFn_zero (hdom i).2, sub_zero, abs_of_nonneg ht.1] at h
    calc |stepFn ω (F i) x' y' t - F i x'| ≤ (passageTime ω x' y' : ℝ) * t := h
      _ ≤ (passageTime ω x' y' : ℝ) * 1 := mul_le_mul_of_nonneg_left ht.2 hD'
      _ = (passageTime ω x' y' : ℝ) := mul_one _
  have hB : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      |(stepFn ω (F i) x y t - stepFn ω (F i) x' y' t) -
        (stepFn ω (F ⟨0, hm⟩) x y t - stepFn ω (F ⟨0, hm⟩) x' y' t)| ≤
      R + 2 * ((passageTime ω x y : ℝ) + (passageTime ω x' y' : ℝ)) := fun i t ht => by
    have a1 := abs_le.1 (hU0 i t ht)
    have a2 := abs_le.1 (hV0 i t ht)
    have a3 := abs_le.1 (hU0 ⟨0, hm⟩ t ht)
    have a4 := abs_le.1 (hV0 ⟨0, hm⟩ t ht)
    have a5 := hR i ⟨0, hm⟩
    have a6 := hR ⟨0, hm⟩ i
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have hVar₁ : ∑ i : Fin m, ∫ t in (0 : ℝ)..1,
      |deriv (fun t => stepFn ω (F (finRotate m i)) x y t - stepFn ω (F i) x y t) t| ≤ V₁ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hV₁
    rw [(stepFn_sub_monotone ω (F (finRotate m i)) (F i) x y (hdom _).1 (hdom _).1).2.1]
    congr 1
    ring
  have hVar₂ : ∑ i : Fin m, ∫ t in (0 : ℝ)..1,
      |deriv (fun t => stepFn ω (F (finRotate m i)) x' y' t - stepFn ω (F i) x' y' t) t| ≤ V₂ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hV₂
    rw [(stepFn_sub_monotone ω (F (finRotate m i)) (F i) x' y' (hdom _).2 (hdom _).2).2.1]
    congr 1
    ring
  exact bondBound_abs_sum_integral_le (finRotate m) ⟨0, hm⟩ (fun i => stepFn ω (F i) x y)
    (fun i => stepFn ω (F i) x' y') hlipU hlipV hB hVar₁ hVar₂

end AhlbergHoffman.A2.Faces
