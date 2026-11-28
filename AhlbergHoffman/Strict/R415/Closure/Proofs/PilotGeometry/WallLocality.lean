/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.RoadRecords
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.GaugeLocality
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RecordWindows
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.LocalRoadRecords
public import AhlbergHoffman.Strict.R415.Integrator.ColumnLocality
import Mathlib.Tactic

/-! # The canonical walls are functions of their column

The locality of an admissible road makes every window record of a canonical wall
measurable for the primitives of the wall's tube, which lies within 23 columns of the wall
(`cell_column_of_tube`). Window records determine the walk (`walk_eq_of_recordEntries`), so two
samples that agree on a column strip of radius at least 23 around `j` have the same wall `j`
(`wall_eq_of_agree`). Only the phase divisor and the scale condition are used.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
open AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
  (comparisonFrame comparisonFrame_transverse norm_comparisonFrame_le comparisonFrame_meshPoint
    comparisonFrame_scaled_smul comparisonFrame_scaled_period comparisonFrame_scaled_transverse
    localityEdges localityPrivate direction inputRoad wallPhaseOrigin)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Frame bounds from the scale condition and the phase divisor alone -/

theorem norm_frame_scaled_le_one' (I : Run P p S)
    (hfine : 100 * (1 + ‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ))
    {x : Plane} (hx : ‖x‖ ≤ 1) : ‖I.plan.g.frame ((1 / (I.n : ℝ)) • x)‖ ≤ 1 := by
  have hn : (0 : ℝ) < I.n := by positivity
  have hop := I.plan.g.frame.toContinuousLinearMap.le_opNorm x
  change ‖I.plan.g.frame x‖ ≤ ‖I.plan.g.frame.toContinuousLinearMap‖ * ‖x‖ at hop
  have hnorm := norm_nonneg I.plan.g.frame.toContinuousLinearMap
  have hf : ‖I.plan.g.frame.toContinuousLinearMap‖ ≤ I.n := by linarith only [hfine, hnorm]
  have hxop : ‖I.plan.g.frame.toContinuousLinearMap‖ * ‖x‖ ≤
      ‖I.plan.g.frame.toContinuousLinearMap‖ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx hnorm
  have hx' : ‖I.plan.g.frame x‖ ≤ I.n := hop.trans (hxop.trans hf)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn)]
  calc
    _ ≤ (1 / (I.n : ℝ)) * (I.n : ℝ) := mul_le_mul_of_nonneg_left hx' (one_div_pos.mpr hn).le
    _ = 1 := by field_simp

theorem comparisonFrame_tube_enlargement' (I : Run P p S)
    (hfine : 100 * (1 + ‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ))
    (o : Fin 2) (z : ℤ × ℤ) (q x v : Plane) (t : ℝ) (hqx : ‖q - x‖ ≤ 1)
    (hx : ‖I.plan.g.frame ((1 / (I.n : ℝ)) • x - t • v)‖ ≤ 10) :
    ‖comparisonFrame I o ((1 / (I.n : ℝ)) • (q + toPlane z)) -
      comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane z) - t • comparisonFrame I o v‖ ≤ 22 := by
  have heq : (1 / (I.n : ℝ)) • (q + toPlane z) - (1 / (I.n : ℝ)) • toPlane z - t • v =
      ((1 / (I.n : ℝ)) • x - t • v) + (1 / (I.n : ℝ)) • (q - x) := by module
  have hb : ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (q + toPlane z) -
      (1 / (I.n : ℝ)) • toPlane z - t • v)‖ ≤ 11 := by
    rw [heq, map_add]
    exact (norm_add_le _ _).trans (by linarith only [hx, norm_frame_scaled_le_one' I hfine hqx])
  have hc := (norm_comparisonFrame_le I o _).trans
    (mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 by norm_num))
  norm_num only at hc
  simpa only [map_sub, map_smul] using hc

theorem locality_edge_coordinates' (I : Run P p S)
    (hfine : 100 * (1 + ‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ))
    (o : Fin 2) (v : Plane) (T : Set Edge) (w : WorldKey) (z : ℤ × ℤ)
    (a b : ℝ) (e : Edge) (he : e ∈ localityEdges I v a b) :
    ∃ t ∈ Icc a b, ∀ i : Fin 2,
      |comparisonFrame I o ((1 / (I.n : ℝ)) •
        Gauges.primitiveLocation I (World.environmentCoordinate T w (Bridge.edgeShift z e))) i -
        comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane z) i - t * comparisonFrame I o v i| ≤ 22 := by
  obtain ⟨x, y, hxy, θ, t, ht, hbound⟩ := he
  have hadj : grid.Adj x y := by simpa only [hxy, SimpleGraph.mem_edgeSet] using e.property
  have hc := comparisonFrame_tube_enlargement' I hfine o z
    ((1 / 2 : ℝ) • (toPlane x + toPlane y)) ((1 - (θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y) v t
    (Recipes.Integrator.LinkCoding.MomentEstimates.midpoint_sub_segment_norm_le_one hadj θ) hbound
  refine ⟨t, ht, fun i => ?_⟩
  rw [Recipes.Integrator.LinkCoding.MomentEstimates.primitiveLocation_environment_edge I T w z e x y
    hxy]
  have hi := (norm_le_pi_norm _ i).trans hc
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using hi

theorem locality_private_coordinates' (I : Run P p S)
    (hfine : 100 * (1 + ‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ))
    (o : Fin 2) (v : Plane) (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ)
    (a b : ℝ) (i : I.U.Index) (hi : i ∈ localityPrivate I v a b) :
    ∃ t ∈ Icc a b, ∀ j : Fin 2,
      |comparisonFrame I o ((1 / (I.n : ℝ)) •
        Gauges.primitiveLocation I (.inr (.inl (r, I.U.shift z i)))) j -
        comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane z) j - t * comparisonFrame I o v j| ≤ 22 := by
  obtain ⟨t, ht, hbound⟩ := hi
  have hc := comparisonFrame_tube_enlargement' I hfine o z (I.U.location i) (I.U.location i) v t
    (by simp only [sub_self, norm_zero]; norm_num) hbound
  refine ⟨t, ht, fun j => ?_⟩
  simp only [Gauges.primitiveLocation, I.U.location_shift]
  have hj := (norm_le_pi_norm _ j).trans hc
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using hj

theorem periods_divisible' (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) :
    ((I.plan.phaseSize : ℕ) : ℤ) ∣ (I.periods o).1 ∧
      ((I.plan.phaseSize : ℕ) : ℤ) ∣ (I.periods o).2 := by
  have hi := Primary.phaseExact_of_dvd I hdiv o.rev
  simpa only [Primary.PhaseExact, Primary.wallPeriod, Fin.rev_rev] using hi

theorem offsetVector_toPlane' (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (o : Fin 2) (a : Fin (I.plan.phaseSize : ℕ)) :
    toPlane (Gauges.offsetVector I (I.periods o) a) =
      Gauges.phaseFraction I a • toPlane (I.periods o) := by
  obtain ⟨u, hu⟩ := (periods_divisible' I hdiv o).1
  obtain ⟨v, hv⟩ := (periods_divisible' I hdiv o).2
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

theorem comparisonFrame_wallPhaseOrigin' (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (kind : WorldKind) (o : Fin 2) (j : ℤ) (b : Fin (I.plan.phaseSize : ℕ)) :
    comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane (wallPhaseOrigin I (Gauges.worldKey kind o 0) j b)) =
      (j : ℝ) • Pi.single 0 1 + Gauges.phaseFraction I b • Pi.single 1 1 := by
  simp only [wallPhaseOrigin, Recipes.Integrator.LinkCoding.MomentEstimates.nominalOrigin_wallCopy,
    Recipes.Integrator.LinkCoding.MomentEstimates.copyOrientation_wallCopy,
    Gauges.orientation_worldKey, R418.toPlane_add, R418.toPlane_zsmul, offsetVector_toPlane' I hdiv,
    smul_add, map_add, comparisonFrame_scaled_smul, comparisonFrame_scaled_period,
    comparisonFrame_scaled_transverse]

/-! ### The tube of a canonical wall lies in its column -/

/-- A primitive within `22` of the wall's nominal line has its column within `23` of the wall. -/
theorem cell_column_of_tube (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (kind : WorldKind) (o : Fin 2) (j : ℤ) (b : Fin (I.plan.phaseSize : ℕ)) (i : I.Coord)
    (t : ℝ)
    (h : |comparisonFrame I o ((1 / (I.n : ℝ)) • Gauges.primitiveLocation I i) 0 -
      comparisonFrame I o ((1 / (I.n : ℝ)) •
        toPlane (wallPhaseOrigin I (Gauges.worldKey kind o 0) j b)) 0 -
      t * comparisonFrame I o (direction I (Gauges.transverse o)) 0| ≤ 22) :
    |(Gauges.cell I (Gauges.worldKey kind o 0) ⟨0, I.plan.phaseSize.pos⟩ i).1 - j| ≤ 23 := by
  rw [comparisonFrame_wallPhaseOrigin' I hdiv kind o j b, comparisonFrame_transverse] at h
  norm_num only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Fin.zero_ne_one,
    Ne.symm Fin.zero_ne_one, ite_true, ite_false, mul_one, mul_zero, add_zero, sub_zero] at h
  set x := comparisonFrame I o ((1 / (I.n : ℝ)) • Gauges.primitiveLocation I i) 0
  have hcell : (Gauges.cell I (Gauges.worldKey kind o 0) ⟨0, I.plan.phaseSize.pos⟩ i).1 = ⌊x⌋ := by
    simp only [Gauges.cell, comparisonFrame_meshPoint]
    rfl
  rw [hcell]
  have hx := abs_le.mp h
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  have hl : ((j - 23 : ℤ) : ℝ) < (⌊x⌋ : ℝ) + 1 := by push_cast; linarith only [hx.1, h1]
  have hu : (⌊x⌋ : ℝ) ≤ ((j + 22 : ℤ) : ℝ) := by push_cast; linarith only [hx.2, h0]
  have hl' : j - 23 < ⌊x⌋ + 1 := by exact_mod_cast hl
  have hu' : ⌊x⌋ ≤ j + 22 := by exact_mod_cast hu
  exact abs_le.mpr ⟨by omega, by omega⟩

/-! ### Samples agreeing on a column have the same wall -/

theorem copyOrientation_eq_transverse (I : Run P p S) (kind : WorldKind) (o : Fin 2) (j : ℤ) :
    Gauges.copyOrientation I (Gauges.wallCopy I (Gauges.worldKey kind o 0) j) =
      Gauges.transverse o := by
  rw [Recipes.Integrator.LinkCoding.MomentEstimates.copyOrientation_wallCopy,
    Gauges.orientation_worldKey]

/-- **Two samples agreeing on a column strip of radius `D ≥ 23` around `j` have the same wall
`j`.** -/
theorem wall_eq_of_agree (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100 * (1 + ‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ))
    (kind : WorldKind) (o : Fin 2) (j : ℤ) {D : ℕ} (hD : 23 ≤ D) {x y : I.Ω}
    (hxy : ∀ i ∈ Gauges.columnSupport I (Gauges.worldKey kind o 0) j D, x i = y i) :
    Links.wall I (Gauges.worldKey kind o 0) j x = Links.wall I (Gauges.worldKey kind o 0) j y := by
  set w := Gauges.worldKey kind o 0
  set J := Gauges.columnSupport I w j D
  have hkey : x (Access.phaseCoord I (Gauges.phaseKey I (Gauges.wallCopy I w j))) =
      y (Access.phaseCoord I (Gauges.phaseKey I (Gauges.wallCopy I w j))) := by
    refine hxy _ ?_
    change |(Gauges.cell I w ⟨0, I.plan.phaseSize.pos⟩
      (Access.phaseCoord I (Gauges.phaseKey I (Gauges.wallCopy I w j)))).1 - j| ≤ D
    rw [Gauges.cell_phaseKey_wallCopy, sub_self, abs_zero]
    positivity
  have hph := Proofs.PilotPorts.phase_eq_of_key I (Gauges.wallCopy I w j) x y hkey
  unfold Links.wall Gauges.road
  rw [hph]
  set b := Gauges.phase I (Gauges.wallCopy I w j) y
  rw [Recipes.Integrator.LinkCoding.MomentEstimates.roadAtPhase_wall_eq I kind o j b]
  set z := wallPhaseOrigin I w j b
  set r := Gauges.seedCopy I (Gauges.wallCopy I w j) z
  apply walk_eq_of_recordEntries
  intro a c hac k
  have hE : ∀ e ∈ localityEdges I (direction I (Gauges.transverse o)) a c,
      World.environmentCoordinate (Gauges.retained I w) w (Bridge.edgeShift z e) ∈ J := by
    intro e he
    obtain ⟨t, -, ht⟩ := locality_edge_coordinates' I hfine o (direction I (Gauges.transverse o))
      (Gauges.retained I w) w z a c e he
    exact (cell_column_of_tube I hdiv kind o j b _ t (ht 0)).trans (by exact_mod_cast hD)
  have hJ : ∀ i ∈ localityPrivate I (direction I (Gauges.transverse o)) a c,
      (.inr (.inl (r, I.U.shift z i)) : I.Coord) ∈ J := by
    intro i hi
    obtain ⟨t, -, ht⟩ := locality_private_coordinates' I hfine o (direction I (Gauges.transverse o))
      r z a c i hi
    exact (cell_column_of_tube I hdiv kind o j b _ t (ht 0)).trans (by exact_mod_cast hD)
  have hm := Recipes.Integrator.LinkCoding.MomentEstimates.measurable_world_record_of_support I
    (inputRoad I (Gauges.transverse o)) (Gauges.retained I w) w r z a c hac.le J hE hJ
  have hf : Measurable[World.observation J] (fun ω : I.Ω =>
      Recipes.Integrator.LinkCoding.RecordData.recordEntry
        (World.record (inputRoad I (Gauges.transverse o)) (Gauges.retained I w) w r z a c hac.le
          ω).2 k) :=
    (Recipes.Integrator.LinkCoding.RecordData.measurable_recordEntry k).comp
      (measurable_snd.comp hm)
  exact Access.eq_of_measurable_iSup_comap hf hxy

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry
