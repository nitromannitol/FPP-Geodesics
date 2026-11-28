/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Colors
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Helpers for the permutation invariance of the three-colour area

Strict colours are unchanged by a common additive constant and by relabelling the scores. A permutation of
the potentials therefore acts on the offsets `(s, t)` by an integer linear map of determinant `±1`.
-/

open MeasureTheory

public section

namespace AhlbergHoffman.A2.Faces

/-- Relabelling the scores does not change whether all three colours are strictly won. -/
theorem areaPerm_hasThree_comp (S : Fin 3 → ℤ × ℤ → ℝ) (σ : Equiv.Perm (Fin 3)) (W : List (ℤ × ℤ)) :
    HasThreeStrictColors (fun i => S (σ i)) W ↔ HasThreeStrictColors S W := by
  have key : ∀ (i : Fin 3) (w : ℤ × ℤ),
      IsStrictColor (fun i => S (σ i)) i w ↔ IsStrictColor S (σ i) w := fun i w => by
    unfold IsStrictColor
    constructor
    · intro h j hj
      simpa using h (σ.symm j) (fun e => hj (by simpa using congrArg σ e))
    · intro h j hj
      exact h (σ j) (fun e => hj (σ.injective e))
  unfold HasThreeStrictColors
  simp only [key]
  exact σ.forall_congr (fun {i} => Iff.rfl)

/-- A common additive constant does not change whether all three colours are strictly won. -/
theorem areaPerm_hasThree_add (S : Fin 3 → ℤ × ℤ → ℝ) (k : ℝ) (W : List (ℤ × ℤ)) :
    HasThreeStrictColors (fun i w => S i w + k) W ↔ HasThreeStrictColors S W := by
  unfold HasThreeStrictColors IsStrictColor
  simp only [add_lt_add_iff_right]

/-- The offset of colour `i` in the offset scores, as a linear function of `(s, t)`. -/
@[expose] def areaPermCoord (i : Fin 3) : ℝ × ℝ →ₗ[ℝ] ℝ :=
  ![0, -LinearMap.fst ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ] i

/-- The offset scores are the potentials plus the linear offsets. -/
theorem areaPerm_offsetScores (φ : Fin 3 → ℤ × ℤ → ℝ) (q : ℝ × ℝ) :
    offsetScores (φ 0) (φ 1) (φ 2) q.1 q.2 = fun i w => φ i w + areaPermCoord i q := by
  ext i w
  fin_cases i <;> simp [offsetScores, areaPermCoord, sub_eq_add_neg]

/-- The linear map taking the offsets of the permuted problem to those of the original one. -/
@[expose] def areaPermLin (a b c : Fin 3) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  LinearMap.prod (areaPermCoord a - areaPermCoord b) (areaPermCoord c - areaPermCoord a)

theorem areaPermLin_apply (a b c : Fin 3) (p : ℝ × ℝ) :
    areaPermLin a b c p = (areaPermCoord a p - areaPermCoord b p, areaPermCoord c p - areaPermCoord a p) :=
  rfl

/-- The offsets of the original problem, after subtracting the first, are the image of the permuted
offsets. -/
theorem areaPermCoord_lin (τ : Equiv.Perm (Fin 3)) (p : ℝ × ℝ) (j : Fin 3) :
    areaPermCoord j (areaPermLin (τ 0) (τ 1) (τ 2) p) = areaPermCoord (τ j) p - areaPermCoord (τ 0) p := by
  fin_cases j <;> simp [areaPermLin_apply, areaPermCoord]

/-- The determinant of the offset change is `±1`. -/
theorem areaPermLin_det (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    |LinearMap.det (areaPermLin a b c)| = 1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all [LinearMap.toMatrix_apply, areaPermLin_apply, areaPermCoord]

/-- The set of offsets with three strict colours for the permuted potentials is the preimage, under the
integer linear map, of the corresponding set for the original potentials. -/
theorem areaPerm_set (φ : Fin 3 → ℤ × ℤ → ℝ) (σ : Equiv.Perm (Fin 3)) (W : List (ℤ × ℤ)) :
    {p : ℝ × ℝ | HasThreeStrictColors (offsetScores (φ (σ 0)) (φ (σ 1)) (φ (σ 2)) p.1 p.2) W} =
      areaPermLin (σ.symm 0) (σ.symm 1) (σ.symm 2) ⁻¹'
        {q : ℝ × ℝ | HasThreeStrictColors (offsetScores (φ 0) (φ 1) (φ 2) q.1 q.2) W} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  rw [areaPerm_offsetScores (fun i => φ (σ i)) p, areaPerm_offsetScores φ]
  rw [← areaPerm_hasThree_add (fun i w => φ i w + areaPermCoord i
    (areaPermLin (σ.symm 0) (σ.symm 1) (σ.symm 2) p)) (areaPermCoord (σ.symm 0) p) W,
    ← areaPerm_hasThree_comp (fun i w => φ i w + areaPermCoord i
    (areaPermLin (σ.symm 0) (σ.symm 1) (σ.symm 2) p) + areaPermCoord (σ.symm 0) p) σ W]
  refine iff_of_eq (congrArg (fun S => HasThreeStrictColors S W) ?_)
  ext i w
  simp only [areaPermCoord_lin, Equiv.symm_apply_apply]
  ring

/-- The integer offset change preserves Lebesgue measure. -/
theorem areaPerm_volume_preimage (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (A : Set (ℝ × ℝ)) : volume (areaPermLin a b c ⁻¹' A) = volume A := by
  have h := areaPermLin_det a b c hab hbc hac
  have hne : LinearMap.det (areaPermLin a b c) ≠ 0 := fun h0 => by simp [h0] at h
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [Measure.addHaar_preimage_linearMap volume hne, abs_inv, h]
  simp

end AhlbergHoffman.A2.Faces
