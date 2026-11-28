/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartA.CyclicOrderAuxAngles
public import AhlbergHoffman.A2.PartA.SlopeSymmetryAux
public import AhlbergHoffman.A2.Surface.SlopeSet
public import Mathlib.MeasureTheory.Measure.Basic

/-!
# Quarter-turn reference order for gap set arguments
-/

@[expose] public section

open Complex
open MeasureTheory

namespace AhlbergHoffman.A2.PartB

/-- Rotate a slope by precomposition with the quarter turn on the plane. -/
noncomputable def quarterRotateSlope (r : Plane →L[ℝ] ℝ) : Plane →L[ℝ] ℝ :=
  r.comp AhlbergHoffman.A2.PartA.planeRotL

theorem slopeNormal_quarterRotate (r : Plane →L[ℝ] ℝ) :
    AhlbergHoffman.A2.PartA.slopeNormal (quarterRotateSlope r) =
      -Complex.I * AhlbergHoffman.A2.PartA.slopeNormal r := by
  have h0 : AhlbergHoffman.A2.PartA.planeRotL (toPlane (1, 0)) = toPlane (0, 1) := by
    rw [AhlbergHoffman.A2.PartA.planeRotL_apply, planeRot]
    ext i
    fin_cases i <;> simp [toPlane]
  have h1 : AhlbergHoffman.A2.PartA.planeRotL (toPlane (0, 1)) = -toPlane (1, 0) := by
    rw [AhlbergHoffman.A2.PartA.planeRotL_apply, planeRot]
    ext i
    fin_cases i <;> simp [toPlane]
  apply Complex.ext
  · simp [quarterRotateSlope, AhlbergHoffman.A2.PartA.slopeNormal,
      ContinuousLinearMap.comp_apply, h0, h1, Complex.mul_re]
  · simp [quarterRotateSlope, AhlbergHoffman.A2.PartA.slopeNormal,
      ContinuousLinearMap.comp_apply, h0, h1, Complex.mul_im]

/-- The quarter-turn family has the stated cyclic order, with the opposite rotation as exterior cut. -/
theorem slopeCCW_rot3_rot2_self_of_supporting {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) :
    SlopeCCW (quarterRotateSlope (quarterRotateSlope (quarterRotateSlope r)))
      (quarterRotateSlope (quarterRotateSlope r)) r := by
  let z := AhlbergHoffman.A2.PartA.slopeNormal r
  have hz : z ≠ 0 := AhlbergHoffman.A2.PartA.slopeNormal_ne_zero_of_supporting hr
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    apply Complex.ext <;> norm_num [Complex.I, Complex.mul_re, Complex.mul_im]
  have h2 : AhlbergHoffman.A2.PartA.slopeNormal
      (quarterRotateSlope (quarterRotateSlope r)) = -z := by
    rw [slopeNormal_quarterRotate, slopeNormal_quarterRotate]
    dsimp [z]
    calc
      (-Complex.I) * ((-Complex.I) * AhlbergHoffman.A2.PartA.slopeNormal r) =
          ((-Complex.I) * (-Complex.I)) * AhlbergHoffman.A2.PartA.slopeNormal r := by ring
      _ = (-1 : ℂ) * AhlbergHoffman.A2.PartA.slopeNormal r := by rw [hI]
      _ = -AhlbergHoffman.A2.PartA.slopeNormal r := by simp
  have h3 : AhlbergHoffman.A2.PartA.slopeNormal
      (quarterRotateSlope (quarterRotateSlope (quarterRotateSlope r))) = Complex.I * z := by
    rw [slopeNormal_quarterRotate, slopeNormal_quarterRotate, slopeNormal_quarterRotate]
    dsimp [z]
    calc
      (-Complex.I) * ((-Complex.I) * ((-Complex.I) * AhlbergHoffman.A2.PartA.slopeNormal r)) =
          (((-Complex.I) * (-Complex.I)) * (-Complex.I)) *
            AhlbergHoffman.A2.PartA.slopeNormal r := by ring
      _ = Complex.I * AhlbergHoffman.A2.PartA.slopeNormal r := by rw [hI]; simp
  change ArgCCW (AhlbergHoffman.A2.PartA.slopeNormal
      (quarterRotateSlope (quarterRotateSlope (quarterRotateSlope r))))
    (AhlbergHoffman.A2.PartA.slopeNormal (quarterRotateSlope (quarterRotateSlope r)))
    (AhlbergHoffman.A2.PartA.slopeNormal r)
  rw [h3, h2]
  have hbase : ArgCCW Complex.I (-1) 1 := by
    refine ⟨Complex.I_ne_zero, by norm_num, by norm_num, Or.inr (Or.inr ?_)⟩
    rw [Complex.arg_one, Complex.arg_I, Complex.arg_neg_one]
    constructor <;> nlinarith [Real.pi_pos]
  simpa only [neg_one_mul, one_mul, z] using
    (AhlbergHoffman.A2.PartA.argCCW_mul_right_iff
      (a := Complex.I) (b := (-1 : ℂ)) (c := (1 : ℂ)) (d := z)
      Complex.I_ne_zero (by norm_num) (by norm_num) hz).mpr hbase

/-- Repeated quarter-turn symmetry supplies canonical families at the next two reference slopes. -/
theorem exists_rotated_reference_families (P : Measure Config) {r : Plane →L[ℝ] ℝ}
    (hr : r ∈ slopeSet P)
    (hrot : ∀ s : Plane →L[ℝ] ℝ, s ∈ slopeSet P →
      ∃ s' ∈ slopeSet P, ∀ x : Plane, s' x = s (planeRot x)) :
    ∃ (qU rE : Plane →L[ℝ] ℝ) (FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
      IsCanonicalFamily P FU qU ∧ IsCanonicalFamily P FE rE ∧
        (∀ x : Plane, qU x = r (planeRot (planeRot (planeRot x)))) ∧
        (∀ x : Plane, rE x = r (planeRot (planeRot x))) := by
  obtain ⟨r₁, hr₁, h₁⟩ := hrot r hr
  obtain ⟨r₂, hr₂, h₂⟩ := hrot r₁ hr₁
  obtain ⟨r₃, hr₃, h₃⟩ := hrot r₂ hr₂
  obtain ⟨FU, hFU⟩ := (show r₃ ∈ slopeSet P from hr₃)
  obtain ⟨FE, hFE⟩ := (show r₂ ∈ slopeSet P from hr₂)
  refine ⟨r₃, r₂, FU, FE, hFU, hFE, ?_, ?_⟩
  · intro x
    rw [h₃ x, h₂ (planeRot x), h₁ (planeRot (planeRot x))]
  · intro x
    rw [h₂ x, h₁ (planeRot x)]

end AhlbergHoffman.A2.PartB
