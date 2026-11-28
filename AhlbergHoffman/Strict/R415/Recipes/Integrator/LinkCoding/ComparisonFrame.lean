/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MeanParameters
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.WallGeometry

/-! # Coordinates of the actual canonical comparison network

Both orientations are
treated on I.Ω; the deterministic frame exchanges their two families.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

def comparisonFrame (I : Run P p S) (o : Fin 2) : Plane ≃L[ℝ] (Fin 2 → ℝ) :=
  networkFrame (Primary.geometry I o)

theorem comparisonFrame_direction (I : Run P p S) (o : Fin 2) :
    comparisonFrame I o (direction I o) = Pi.single 0 1 := by
  fin_cases o
  · exact networkFrame_directionA I.plan.g
  · change networkFrame (Primary.swapGeometry I.plan.g) (directionB I.plan.g) = _
    rw [← Primary.directionA_swapGeometry]
    exact networkFrame_directionA _

theorem comparisonFrame_transverse (I : Run P p S) (o : Fin 2) :
    comparisonFrame I o (direction I (Gauges.transverse o)) = Pi.single 1 1 := by
  fin_cases o
  · exact networkFrame_directionB I.plan.g
  · change networkFrame (Primary.swapGeometry I.plan.g) (directionA I.plan.g) = _
    rw [← Primary.directionB_swapGeometry]
    exact networkFrame_directionB _

theorem norm_comparisonFrame_le (I : Run P p S) (o : Fin 2) (x : Plane) :
    ‖comparisonFrame I o x‖ ≤ 2 * ‖I.plan.g.frame x‖ := by
  have h := norm_networkFrame_le_two (Primary.geometry I o) x
  rwa [Primary.norm_geometry_frame] at h

theorem comparisonFrame_meshPoint (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : Plane) :
    Gauges.meshPoint I (Gauges.worldKey kind o 0) x =
      (comparisonFrame I o ((1 / (I.n : ℝ)) • x) 0,
        comparisonFrame I o ((1 / (I.n : ℝ)) • x) 1) := by
  rw [meshPoint_zero_origin]
  fin_cases o
  · rfl
  · apply Prod.ext
    · change networkFrame I.plan.g ((1 / (I.n : ℝ)) • x) 1 =
        networkFrame (Primary.swapGeometry I.plan.g) ((1 / (I.n : ℝ)) • x) 0
      change _ = (1 - (I.plan.g.s : ℝ)^2)⁻¹ *
        shearMap (-(I.plan.g.s : ℝ)) (Primary.swapCoordinates (I.plan.g.frame ((1 / (I.n : ℝ)) • x))) 0
      rw [networkFrame_one, shearMap_zero]
      change _ = (1 - (I.plan.g.s : ℝ)^2)⁻¹ *
        (I.plan.g.frame ((1 / (I.n : ℝ)) • x) 1 +
          (-(I.plan.g.s : ℝ)) * I.plan.g.frame ((1 / (I.n : ℝ)) • x) 0)
      ring
    · change networkFrame I.plan.g ((1 / (I.n : ℝ)) • x) 0 =
        networkFrame (Primary.swapGeometry I.plan.g) ((1 / (I.n : ℝ)) • x) 1
      change _ = (1 - (I.plan.g.s : ℝ)^2)⁻¹ *
        shearMap (-(I.plan.g.s : ℝ)) (Primary.swapCoordinates (I.plan.g.frame ((1 / (I.n : ℝ)) • x))) 1
      rw [networkFrame_zero, shearMap_one]
      change _ = (1 - (I.plan.g.s : ℝ)^2)⁻¹ *
        ((-(I.plan.g.s : ℝ)) * I.plan.g.frame ((1 / (I.n : ℝ)) • x) 1 +
          I.plan.g.frame ((1 / (I.n : ℝ)) • x) 0)
      ring

theorem periods_divisible (I : Run P p S) (H : ℕ) (h : MeanSide I H) (o : Fin 2) :
    ((I.plan.phaseSize : ℕ) : ℤ) ∣ (I.periods o).1 ∧
      ((I.plan.phaseSize : ℕ) : ℤ) ∣ (I.periods o).2 := by
  have hi := Primary.phaseExact_of_dvd I h.phase o.rev
  simpa only [Primary.PhaseExact, Primary.wallPeriod, Fin.rev_rev] using hi

theorem offsetVector_toPlane (I : Run P p S) (H : ℕ) (h : MeanSide I H)
    (o : Fin 2) (a : Fin (I.plan.phaseSize : ℕ)) :
    toPlane (Gauges.offsetVector I (I.periods o) a) =
      Gauges.phaseFraction I a • toPlane (I.periods o) := by
  obtain ⟨u, hu⟩ := (periods_divisible I H h o).1
  obtain ⟨v, hv⟩ := (periods_divisible I H h o).2
  have hm : ((I.plan.phaseSize : ℕ) : ℤ) ≠ 0 := by positivity
  have hq (t : ℤ) : (a.val : ℤ) * (((I.plan.phaseSize : ℕ) : ℤ) * t) /
      ((I.plan.phaseSize : ℕ) : ℤ) = (a.val : ℤ) * t := by
    rw [show (a.val : ℤ) * (((I.plan.phaseSize : ℕ) : ℤ) * t) =
      ((I.plan.phaseSize : ℕ) : ℤ) * ((a.val : ℤ) * t) by ring,
      Int.mul_ediv_cancel_left _ hm]
  have hmreal : (I.plan.phaseSize : ℝ) ≠ 0 := by positivity
  ext i
  fin_cases i
  · change (((a.val : ℤ) * (I.periods o).1 / ((I.plan.phaseSize : ℕ) : ℤ) : ℤ) : ℝ) =
      Gauges.phaseFraction I a * ((I.periods o).1 : ℝ)
    rw [hu, hq]
    simp only [Int.cast_mul, Int.cast_natCast, Gauges.phaseFraction]
    field_simp
  · change (((a.val : ℤ) * (I.periods o).2 / ((I.plan.phaseSize : ℕ) : ℤ) : ℤ) : ℝ) =
      Gauges.phaseFraction I a * ((I.periods o).2 : ℝ)
    rw [hv, hq]
    simp only [Int.cast_mul, Int.cast_natCast, Gauges.phaseFraction]
    field_simp

theorem meanSide_network_scale (I : Run P p S) (H : ℕ) (hside : MeanSide I H) :
    ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ) := by
  have hop : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤
      2*‖I.plan.g.frame.toContinuousLinearMap‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have hx := I.plan.g.frame.toContinuousLinearMap.le_opNorm x
    change ‖I.plan.g.frame x‖ ≤ ‖I.plan.g.frame.toContinuousLinearMap‖*‖x‖ at hx
    exact (norm_networkFrame_le_two I.plan.g x).trans
      (by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ 2 by norm_num)))
  have hn := norm_nonneg I.plan.g.frame.toContinuousLinearMap
  linarith only [hop,hn,hside.scale]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
