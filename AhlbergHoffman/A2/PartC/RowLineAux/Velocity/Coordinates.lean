/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.R418.Basic.Plane
import Mathlib.Tactic.FieldSimp

/-! # Integer coordinates normal and parallel to the invariant translation -/

@[expose] public section

namespace AhlbergHoffman.A2.PartC.RowVelocity

/-- A primitive normal admits an integer vector with dot product one. -/
theorem exists_dotZ_eq_one {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ) :
    ∃ ζ : ℤ × ℤ, dotZ ξ ζ = 1 := by
  refine ⟨(Int.gcdA ξ.1 ξ.2, Int.gcdB ξ.1 ξ.2), ?_⟩
  change ξ.1 * Int.gcdA ξ.1 ξ.2 + ξ.2 * Int.gcdB ξ.1 ξ.2 = 1
  rw [← Int.gcd_eq_gcd_ab, hξ]
  rfl

theorem primitive_ne_zero {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ) : ξ ≠ 0 := by
  intro h
  subst ξ
  norm_num [IsPrimitiveVec] at hξ

theorem rotZ_ne_zero {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ) : rotZ ξ ≠ 0 := by
  intro h
  apply primitive_ne_zero hξ
  apply Prod.ext
  · change ξ.1 = 0
    exact congrArg Prod.snd h
  · have hh := congrArg Prod.fst h
    change ξ.2 = 0
    exact neg_eq_zero.1 hh

theorem dotZ_add (ξ x y : ℤ × ℤ) : dotZ ξ (x + y) = dotZ ξ x + dotZ ξ y := by
  simp only [dotZ, Prod.fst_add, Prod.snd_add]
  ring

theorem dotZ_zsmul (ξ x : ℤ × ℤ) (a : ℤ) : dotZ ξ (a • x) = a * dotZ ξ x := by
  simp only [dotZ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem dotZ_sub (ξ x y : ℤ × ℤ) : dotZ ξ (x - y) = dotZ ξ x - dotZ ξ y := by
  simp only [dotZ, Prod.fst_sub, Prod.snd_sub]
  ring

theorem dotZ_rotZ (ξ : ℤ × ℤ) : dotZ ξ (rotZ ξ) = 0 := by
  simp only [dotZ, rotZ]
  ring

/-- The second integer coordinate in the basis consisting of a Bézout vector and `rotZ ξ`. -/
def parallelCoord (ζ z : ℤ × ℤ) : ℤ := ζ.1 * z.2 - ζ.2 * z.1

theorem parallelCoord_neg (ζ x : ℤ × ℤ) : parallelCoord ζ (-x) = -parallelCoord ζ x := by
  simp only [parallelCoord, Prod.fst_neg, Prod.snd_neg]
  ring

theorem dotZ_neg (ξ x : ℤ × ℤ) : dotZ ξ (-x) = -dotZ ξ x := by
  simp only [dotZ, Prod.fst_neg, Prod.snd_neg]
  ring

theorem decompose {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1) (z : ℤ × ℤ) :
    z = dotZ ξ z • ζ + parallelCoord ζ z • rotZ ξ := by
  have h : ξ.1 * ζ.1 + ξ.2 * ζ.2 = 1 := hζ
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      dotZ, rotZ, parallelCoord, smul_eq_mul]
  · calc
      z.1 = z.1 * (ξ.1 * ζ.1 + ξ.2 * ζ.2) := by rw [h, mul_one]
      _ = _ := by ring
  · calc
      z.2 = z.2 * (ξ.1 * ζ.1 + ξ.2 * ζ.2) := by rw [h, mul_one]
      _ = _ := by ring

theorem basis_injective {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1) :
    Function.Injective (fun p : ℤ × ℤ => p.1 • ζ + p.2 • rotZ ξ) := by
  intro p q hpq
  have ha := congrArg (dotZ ξ) hpq
  simp only [dotZ_add, dotZ_zsmul, dotZ_rotZ, hζ, mul_one, mul_zero, add_zero] at ha
  have hdet : parallelCoord ζ (rotZ ξ) = 1 := by
    change ζ.1 * ξ.1 - ζ.2 * -ξ.2 = 1
    simpa only [dotZ, mul_neg, sub_neg_eq_add, mul_comm] using hζ
  have hb := congrArg (parallelCoord ζ) hpq
  have hf (p : ℤ × ℤ) : parallelCoord ζ (p.1 • ζ + p.2 • rotZ ξ) = p.2 := by
    change ζ.1 * ξ.1 - ζ.2 * -ξ.2 = 1 at hdet
    change ζ.1 * (p.1 * ζ.2 + p.2 * ξ.1) -
      ζ.2 * (p.1 * ζ.1 + p.2 * -ξ.2) = p.2
    calc
      _ = p.2 * (ζ.1 * ξ.1 - ζ.2 * -ξ.2) := by ring
      _ = p.2 := by rw [hdet, mul_one]
  rw [hf, hf] at hb
  exact Prod.ext ha hb

/-- A nonzero real vector orthogonal to the normal is a nonzero multiple of its quarter turn. -/
theorem exists_smul_rotZ {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ) {V : Plane}
    (hV : V ≠ 0) (horth : (ξ.1 : ℝ) * V 0 + (ξ.2 : ℝ) * V 1 = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ V = c • toPlane (rotZ ξ) := by
  by_cases hx : ξ.1 = 0
  · have hy : ξ.2 ≠ 0 := by
      intro hy
      exact primitive_ne_zero hξ (Prod.ext hx hy)
    have hyr : (ξ.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 hy
    have hv1 : V 1 = 0 := by
      simp only [hx, Int.cast_zero, zero_mul, zero_add] at horth
      exact (mul_eq_zero.1 horth).resolve_left hyr
    refine ⟨-V 0 / (ξ.2 : ℝ), ?_, ?_⟩
    · intro hc
      have hv0 : V 0 = 0 := neg_eq_zero.1 ((div_eq_zero_iff).1 hc |>.resolve_right hyr)
      apply hV
      ext i
      fin_cases i <;> assumption
    · ext i
      fin_cases i
      · change V 0 = (-V 0 / (ξ.2 : ℝ)) * (-ξ.2 : ℤ)
        push_cast
        field_simp
      · change V 1 = (-V 0 / (ξ.2 : ℝ)) * (ξ.1 : ℝ)
        rw [hx, Int.cast_zero, mul_zero, hv1]
  · have hxr : (ξ.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 hx
    refine ⟨V 1 / (ξ.1 : ℝ), ?_, ?_⟩
    · intro hc
      have hv1 : V 1 = 0 := (div_eq_zero_iff.1 hc).resolve_right hxr
      have hv0 : V 0 = 0 := by
        rw [hv1, mul_zero, add_zero] at horth
        exact (mul_eq_zero.1 horth).resolve_left hxr
      apply hV
      ext i
      fin_cases i <;> assumption
    · ext i
      fin_cases i
      · change V 0 = (V 1 / (ξ.1 : ℝ)) * (-ξ.2 : ℤ)
        rw [Int.cast_neg, div_mul_eq_mul_div]
        apply (eq_div_iff hxr).2
        calc
          V 0 * (ξ.1 : ℝ) = -((ξ.2 : ℝ) * V 1) := by linarith only [horth]
          _ = _ := by ring
      · change V 1 = (V 1 / (ξ.1 : ℝ)) * (ξ.1 : ℝ)
        exact (div_mul_cancel₀ (V 1) hxr).symm

end AhlbergHoffman.A2.PartC.RowVelocity
