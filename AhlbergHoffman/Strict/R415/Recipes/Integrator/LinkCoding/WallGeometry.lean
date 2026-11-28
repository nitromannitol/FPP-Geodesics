/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.ConditionalGauge
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.NetworkFrame

/-! # Canonical wall positions and marked registrations

These are deterministic identities for the actual recipe labels.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem periods_toPlane (I : Run P p S) (o : Fin 2) :
    toPlane (I.periods o) = (I.n : ℝ) • direction I o := by
  fin_cases o
  · exact Classical.choose_spec I.roads.2.1.period_lattice
  · exact Classical.choose_spec I.roads.2.2.period_lattice

theorem geometry_d_pos (I : Run P p S) : 0 < 1 - (I.plan.g.s : ℝ)^2 := by
  have h0 : (0 : ℝ) < I.plan.g.s := by exact_mod_cast I.plan.g.s_pos
  have h1 : I.plan.g.s < 1 := I.plan.g.s_lt.trans (by norm_num)
  have h2 : (I.plan.g.s : ℝ) < 1 := by exact_mod_cast h1
  nlinarith

theorem periodCoordinates_add (I : Run P p S) (x y : ℤ × ℤ) :
    Gauges.periodCoordinates I (x + y) = Gauges.periodCoordinates I x +
      Gauges.periodCoordinates I y := by
  apply Prod.ext
  · change (Gauges.periodCoordinates I (x + y)).1 =
      (Gauges.periodCoordinates I x).1 + (Gauges.periodCoordinates I y).1
    simp only [Gauges.periodCoordinates_eq, R418.toPlane_add, smul_add, map_add, Pi.add_apply]
    ring
  · change (Gauges.periodCoordinates I (x + y)).2 =
      (Gauges.periodCoordinates I x).2 + (Gauges.periodCoordinates I y).2
    simp only [Gauges.periodCoordinates_eq, R418.toPlane_add, smul_add, map_add, Pi.add_apply]
    ring

theorem periodCoordinates_zsmul (I : Run P p S) (k : ℤ) (x : ℤ × ℤ) :
    Gauges.periodCoordinates I (k • x) = k • Gauges.periodCoordinates I x := by
  apply Prod.ext
  · rw [Prod.smul_fst]
    conv_rhs => rw [zsmul_eq_mul]
    change (Gauges.periodCoordinates I (k • x)).1 = (k : ℝ) * (Gauges.periodCoordinates I x).1
    simp only [Gauges.periodCoordinates_eq, R418.toPlane_zsmul, smul_comm (1 / (I.n : ℝ)),
      map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [Prod.smul_snd]
    conv_rhs => rw [zsmul_eq_mul]
    change (Gauges.periodCoordinates I (k • x)).2 = (k : ℝ) * (Gauges.periodCoordinates I x).2
    simp only [Gauges.periodCoordinates_eq, R418.toPlane_zsmul, smul_comm (1 / (I.n : ℝ)),
      map_smul, Pi.smul_apply, smul_eq_mul]
    ring

theorem periodCoordinates_periods (I : Run P p S) (o : Fin 2) :
    Gauges.periodCoordinates I (I.periods o) = if o = 0 then (1, 0) else (0, 1) := by
  have hn : (I.n : ℝ) ≠ 0 := by positivity
  have hd := ne_of_gt (geometry_d_pos I)
  fin_cases o
  · change Gauges.periodCoordinates I (I.periods 0) = (1, 0)
    rw [Gauges.periodCoordinates_eq]
    rw [periods_toPlane]
    change (let y := I.plan.g.frame ((1 / (I.n : ℝ)) • ((I.n : ℝ) • directionA I.plan.g))
      ; ((y 0 - (I.plan.g.s : ℝ) * y 1) / _, (y 1 - (I.plan.g.s : ℝ) * y 0) / _)) = _
    simp only [smul_smul, one_div, inv_mul_cancel₀ hn, one_smul, frame_directionA]
    apply Prod.ext <;> dsimp only <;> norm_num
    exact (div_eq_one_iff_eq hd).mpr (by ring)
  · change Gauges.periodCoordinates I (I.periods 1) = (0, 1)
    rw [Gauges.periodCoordinates_eq]
    rw [periods_toPlane]
    change (let y := I.plan.g.frame ((1 / (I.n : ℝ)) • ((I.n : ℝ) • directionB I.plan.g))
      ; ((y 0 - (I.plan.g.s : ℝ) * y 1) / _, (y 1 - (I.plan.g.s : ℝ) * y 0) / _)) = _
    simp only [smul_smul, one_div, inv_mul_cancel₀ hn, one_smul, frame_directionB]
    apply Prod.ext <;> dsimp only <;> norm_num
    exact (div_eq_one_iff_eq hd).mpr (by ring)

theorem normalizedPosition_add_period (I : Run P p S) (o : Fin 2) (x : ℤ × ℤ) (k : ℤ) :
    Gauges.normalizedPosition I o (x + k • I.periods o) = Gauges.normalizedPosition I o x := by
  unfold Gauges.normalizedPosition
  rw [periodCoordinates_add, periodCoordinates_zsmul, periodCoordinates_periods]
  fin_cases o
  · change x + k • I.periods 0 -
      ⌊(Gauges.periodCoordinates I x).1 + k • (1 : ℝ)⌋ • I.periods 0 =
      x - ⌊(Gauges.periodCoordinates I x).1⌋ • I.periods 0
    have hk : k • (1 : ℝ) = (k : ℝ) := by simp only [zsmul_eq_mul, mul_one]
    rw [hk, Int.floor_add_intCast, add_zsmul]
    abel
  · change x + k • I.periods 1 -
      ⌊(Gauges.periodCoordinates I x).2 + k • (1 : ℝ)⌋ • I.periods 1 =
      x - ⌊(Gauges.periodCoordinates I x).2⌋ • I.periods 1
    have hk : k • (1 : ℝ) = (k : ℝ) := by simp only [zsmul_eq_mul, mul_one]
    rw [hk, Int.floor_add_intCast, add_zsmul]
    abel

theorem normalizedPosition_congr (I : Run P p S) (o : Fin 2) {x y : ℤ × ℤ}
    (h : (x : RoadPosition (I.periods o)) = y) :
    Gauges.normalizedPosition I o x = Gauges.normalizedPosition I o y := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp h)
  have hx : x = y + k • I.periods o := by rw [hk]; abel
  rw [hx, normalizedPosition_add_period]

theorem normalizedPosition_transverse (I : Run P p S) (o : Fin 2) (j : ℤ) :
    Gauges.normalizedPosition I (Gauges.transverse o) (j • I.periods o) = j • I.periods o := by
  unfold Gauges.normalizedPosition
  rw [periodCoordinates_zsmul, periodCoordinates_periods]
  fin_cases o <;> norm_num [Gauges.transverse]

theorem copyOrigin_wallCopy (I : Run P p S) (w : WorldKey) (j : ℤ) :
    Gauges.copyOrigin I (Gauges.wallCopy I w j) = j • I.periods (Gauges.orientation w) := by
  unfold Gauges.wallCopy Gauges.copyOrigin
  split_ifs with ho
  · change Gauges.normalizedPosition I 1
      (Quotient.out ((j • I.periods 0 : ℤ × ℤ) : RoadPosition (I.periods 1))) = _
    rw [normalizedPosition_congr I 1 (Quotient.out_eq' _)]
    rw [ho]
    exact normalizedPosition_transverse I 0 j
  · have h1 : Gauges.orientation w = 1 := by
      apply Fin.ext
      have hlt := (Gauges.orientation w).isLt
      have hne : (Gauges.orientation w).val ≠ 0 := fun h => ho (Fin.ext h)
      omega
    change Gauges.normalizedPosition I 0
      (Quotient.out ((j • I.periods 1 : ℤ × ℤ) : RoadPosition (I.periods 0))) = _
    rw [normalizedPosition_congr I 0 (Quotient.out_eq' _), h1]
    exact normalizedPosition_transverse I 1 j

theorem nominalOrigin_wallCopy (I : Run P p S) (w : WorldKey) (j : ℤ) :
    Gauges.nominalOrigin I (Gauges.wallCopy I w j) = j • I.periods (Gauges.orientation w) := by
  rw [Gauges.nominalOrigin, copyOrigin_wallCopy]
  simp only [Gauges.wallCopy, Gauges.offsetVector, Nat.cast_zero,
    zero_mul, Int.zero_ediv, Prod.mk_zero_zero, add_zero]

theorem copyOrientation_wallCopy (I : Run P p S) (w : WorldKey) (j : ℤ) :
    Gauges.copyOrientation I (Gauges.wallCopy I w j) = Gauges.transverse (Gauges.orientation w) := by
  unfold Gauges.copyOrientation Gauges.wallCopy
  split_ifs with ho
  · simp [ho, Gauges.transverse]
  · have h1 : Gauges.orientation w = 1 := by
      apply Fin.ext
      have hlt := (Gauges.orientation w).isLt
      have hne : (Gauges.orientation w).val ≠ 0 := fun h => ho (Fin.ext h)
      omega
    simp [h1, Gauges.transverse]

theorem networkFrame_zero (I : Run P p S) (x : Plane) :
    networkFrame I.plan.g x 0 =
      (I.plan.g.frame x 0 - (I.plan.g.s : ℝ) * I.plan.g.frame x 1) /
        (1 - (I.plan.g.s : ℝ)^2) := by
  change ((1 - (I.plan.g.s : ℝ)^2)⁻¹ • shearMap (-(I.plan.g.s : ℝ)) (I.plan.g.frame x)) 0 = _
  rw [Pi.smul_apply, smul_eq_mul, shearMap_zero]
  ring

theorem networkFrame_one (I : Run P p S) (x : Plane) :
    networkFrame I.plan.g x 1 =
      (I.plan.g.frame x 1 - (I.plan.g.s : ℝ) * I.plan.g.frame x 0) /
        (1 - (I.plan.g.s : ℝ)^2) := by
  change ((1 - (I.plan.g.s : ℝ)^2)⁻¹ • shearMap (-(I.plan.g.s : ℝ)) (I.plan.g.frame x)) 1 = _
  rw [Pi.smul_apply, smul_eq_mul, shearMap_one]
  ring

theorem meshPoint_zero_origin (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : Plane) :
    Gauges.meshPoint I (Gauges.worldKey kind o 0) x =
      (networkFrame I.plan.g ((1 / (I.n : ℝ)) • x) o,
        networkFrame I.plan.g ((1 / (I.n : ℝ)) • x) (Gauges.transverse o)) := by
  have h0 : toPlane (0 : ℤ × ℤ) = (0 : Plane) := by ext i; fin_cases i <;> simp [toPlane]
  simp only [Gauges.meshPoint, Gauges.origin_worldKey, Gauges.orientation_worldKey, h0, sub_zero]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
