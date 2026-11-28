/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Tracking
public import AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic

/-! # Exact lattice phase displacements

The modulus is fixed by the plan,
before the scale and the input roads. Only the proved arithmetic denominator
lemma of the primary construction is used; no primary physical realization is
identified with the shared recipe.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem phaseDivisor_pos {f : FlatFace μ} (b : Plan f) : 0 < PhaseArithmetic.phaseDivisor b := by
  unfold PhaseArithmetic.phaseDivisor PhaseArithmetic.wallDenominator
  positivity

theorem periods_phaseSize_dvd (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) :
    ((I.plan.phaseSize : ℕ) : ℤ) ∣ (I.periods o).1 ∧
      ((I.plan.phaseSize : ℕ) : ℤ) ∣ (I.periods o).2 := by
  simpa only [Primary.PhaseExact, Primary.wallPeriod, Fin.rev_rev] using
    PhaseArithmetic.phaseExact_of_dvd I hdiv o.rev

theorem offsetVector_toPlane (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) :
    toPlane (Gauges.offsetVector I (I.periods o) a) =
      Gauges.phaseFraction I a • toPlane (I.periods o) := by
  have hphase := PhaseArithmetic.phaseExact_of_dvd I hdiv o.rev
  have hperiod : Primary.wallPeriod I o.rev = I.periods o := by
    simp only [Primary.wallPeriod, Fin.rev_rev]
  have hd := periods_phaseSize_dvd I hdiv o
  have hoff : Gauges.offsetVector I (I.periods o) a =
      (a.val : ℤ) • Primary.phaseStep I o.rev := by
    apply Prod.ext
    · change (a.val : ℤ) * (I.periods o).1 / (I.plan.phaseSize : ℕ) =
        (a.val : ℤ) * ((Primary.wallPeriod I o.rev).1 / (I.plan.phaseSize : ℕ))
      rw [hperiod, Int.mul_ediv_assoc _ hd.1]
    · change (a.val : ℤ) * (I.periods o).2 / (I.plan.phaseSize : ℕ) =
        (a.val : ℤ) * ((Primary.wallPeriod I o.rev).2 / (I.plan.phaseSize : ℕ))
      rw [hperiod, Int.mul_ediv_assoc _ hd.2]
  have hm : ((I.plan.phaseSize : ℕ) : ℝ) ≠ 0 := by positivity
  have he := congrArg toPlane (Primary.phaseSize_smul_phaseStep I o.rev hphase)
  rw [R418.toPlane_zsmul, hperiod] at he
  have he' := congrArg (fun x : Plane => ((I.plan.phaseSize : ℕ) : ℝ)⁻¹ • x) he
  simp only [Int.cast_natCast, smul_smul, inv_mul_cancel₀ hm, one_smul] at he'
  rw [hoff, R418.toPlane_zsmul, he', smul_smul]
  simp only [Int.cast_natCast, Gauges.phaseFraction, div_eq_mul_inv]

theorem scaled_offsetVector (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) :
    (1 / (I.n : ℝ)) • toPlane (Gauges.offsetVector I (I.periods o) a) =
      Gauges.phaseFraction I a • direction I o := by
  rw [offsetVector_toPlane I hdiv, toPlane_periods, smul_smul, smul_smul]
  congr 1
  calc
    (1 / (I.n : ℝ)) * Gauges.phaseFraction I a * (I.n : ℝ) =
      ((1 / (I.n : ℝ)) * (I.n : ℝ)) * Gauges.phaseFraction I a := by ring
    _ = _ := by rw [one_div_mul_cancel (by exact_mod_cast I.n.ne_zero), one_mul]

theorem copyOrientation_seedCopy (I : Run P p S)
    (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) :
    Gauges.copyOrientation I (Gauges.seedCopy I r z) = Gauges.copyOrientation I r := by
  rcases r with ⟨t, q | q⟩ <;> rfl

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
