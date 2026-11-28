/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Primary.Reduction

/-! # The `H5` side conditions can be met in the schedule order

`n` is restricted to sufficiently divisible integers so that every phase displacement is a
lattice translation.

The side conditions are: divisibility of `n` by `phaseDivisor I.plan`, a number fixed by
the plan (phase denominator and the rational wall directions of both geometries), so it is
a threshold condition (`Schedule.threshold`'s divisor); the plan geometry having the
requested slope; and inequalities `C₁ ≥ 5 Cg`, `C₀ ≥ 4Cg + 2Cs + CN`,
`Kδ ≥ (15376 CX + 4CR + 4CN)/δ` between schedule numbers and the structural constants of
the gauge and link inputs, each met by choosing the later number after the earlier ones.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Primary

open Integrator

theorem toPlane_coord_zero (z : ℤ × ℤ) : toPlane z 0 = (z.1 : ℝ) := by simp [toPlane]

theorem toPlane_coord_one (z : ℤ × ℤ) : toPlane z 1 = (z.2 : ℝ) := by simp [toPlane]

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The wall direction of a road geometry has rational coordinates. -/
theorem directionB_rational (g : RoadGeometry f) (i : Fin 2) :
    ∃ q : ℚ, Roads.directionB g i = q := by
  obtain ⟨q1, hq1⟩ := g.rational_basis 1 i
  obtain ⟨q0, hq0⟩ := g.rational_basis 0 i
  refine ⟨q1 + g.s * q0, ?_⟩
  simp only [Roads.directionB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq1, hq0]
  push_cast
  ring

/-- A common denominator of the wall direction's coordinates. -/
def wallDenominator (g : RoadGeometry f) : ℕ :=
  (Classical.choose (directionB_rational g 0)).den * (Classical.choose (directionB_rational g 1)).den

theorem wallDenominator_mul (g : RoadGeometry f) (i : Fin 2) :
    ∃ z : ℤ, (wallDenominator g : ℝ) * Roads.directionB g i = z := by
  set q0 := Classical.choose (directionB_rational g 0)
  set q1 := Classical.choose (directionB_rational g 1)
  have h0 : Roads.directionB g 0 = q0 := Classical.choose_spec (directionB_rational g 0)
  have h1 : Roads.directionB g 1 = q1 := Classical.choose_spec (directionB_rational g 1)
  fin_cases i
  · refine ⟨q0.num * q1.den, ?_⟩
    change ((q0.den * q1.den : ℕ) : ℝ) * Roads.directionB g 0 = _
    rw [h0]
    have hq : ((q0.den * q1.den : ℕ) : ℚ) * q0 = ((q0.num * q1.den : ℤ) : ℚ) := by
      push_cast
      rw [mul_comm (q0.den : ℚ) (q1.den : ℚ), mul_assoc, mul_comm (q0.den : ℚ) q0,
        Rat.mul_den_eq_num]
      ring
    exact_mod_cast hq
  · refine ⟨q1.num * q0.den, ?_⟩
    change ((q0.den * q1.den : ℕ) : ℝ) * Roads.directionB g 1 = _
    rw [h1]
    have hq : ((q0.den * q1.den : ℕ) : ℚ) * q1 = ((q1.num * q0.den : ℤ) : ℚ) := by
      push_cast
      rw [mul_assoc, mul_comm (q1.den : ℚ) q1, Rat.mul_den_eq_num]
      ring
    exact_mod_cast hq

/-- The divisor of `n` that makes every wall phase a lattice step in both directions:
the phase denominator times the wall-direction denominators of both geometries. It
depends only on the plan. -/
def phaseDivisor (b : Plan f) : ℕ :=
  (b.phaseSize : ℕ) * (wallDenominator b.g * wallDenominator (swapGeometry b.g))

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}
  (I : Run P p S)

theorem wallDenominator_dvd (o : Fin 2) :
    wallDenominator (geometry I o) ∣
      wallDenominator I.plan.g * wallDenominator (swapGeometry I.plan.g) := by
  unfold geometry
  split_ifs
  · exact Dvd.intro _ rfl
  · exact Dvd.intro_left _ rfl

/-- Divisibility of `n` by `phaseDivisor I.plan` gives `PhaseExact` in both directions. -/
theorem phaseExact_of_dvd (h : phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) :
    PhaseExact I o := by
  set m : ℕ := (I.plan.phaseSize : ℕ)
  set D : ℕ := wallDenominator (geometry I o)
  have hmD : m * D ∣ (I.n : ℕ) :=
    (Nat.mul_dvd_mul_left m (wallDenominator_dvd I o)).trans h
  obtain ⟨t, ht⟩ := hmD
  have hcoord (c : Fin 2) (zc : ℤ) (hz : (D : ℝ) * Roads.directionB (geometry I o) c = zc)
      (w : ℤ) (hw : (w : ℝ) = (I.n : ℝ) * Roads.directionB (geometry I o) c) :
      ((m : ℕ) : ℤ) ∣ w := by
    refine ⟨(t : ℤ) * zc, ?_⟩
    have hn : ((I.n : ℕ) : ℝ) = (m : ℝ) * D * t := by exact_mod_cast ht
    have hreal : (w : ℝ) = ((m : ℤ) * ((t : ℤ) * zc) : ℤ) := by
      rw [hw, hn]
      push_cast
      rw [← hz]
      ring
    exact_mod_cast hreal
  have hper := toPlane_wallPeriod I o
  obtain ⟨z0, hz0⟩ := wallDenominator_mul (geometry I o) 0
  obtain ⟨z1, hz1⟩ := wallDenominator_mul (geometry I o) 1
  constructor
  · apply hcoord 0 z0 hz0
    rw [← toPlane_coord_zero, hper, PiLp.smul_apply, smul_eq_mul]
  · apply hcoord 1 z1 hz1
    rw [← toPlane_coord_one, hper, PiLp.smul_apply, smul_eq_mul]

end AhlbergHoffman.Strict.R415.Recipes.Primary
