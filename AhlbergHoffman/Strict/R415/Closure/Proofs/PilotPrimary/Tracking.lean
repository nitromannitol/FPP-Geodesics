/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.RoadReuse
import AhlbergHoffman.R418.Basic.Plane

/-! # Tracking of the baselines and walls of the shared realization

The cut `c_i` has baseline parameter `i + O(r)` and wall height `is + O(r)`. A phased wall is a
lattice translate of the wall rule once the phase denominator divides the wall period, and every
road is an input rule on a world input with the input road's law.

Exact positions: the canonical representative of a periodic class (`Gauges.normalizedPosition`)
is the class's own point when its component along the copy's period is zero. Hence the primary
baseline has nominal origin `0`, the spare baseline `spareOrigin` (height `10 s`, under
`Side.phase_divisor` and `Side.rows`), and wall `j` of every world of orientation `o` the point
`jA` plus its phase offset `φ_j B`. Each road is the input rule on a world input with exactly the
input road's law (`World.measurePreserving_translated_input`, needs `IsIIDWeights P F`), so the
input's a.s. tracking transfers; with all walls tracked, the planar meeting lemmas give every
canonical meeting.

This follows `Recipes/Primary/Displacement.lean` and `Tracking.lean`, with the worlds generalized to
starts `i • period` (transition worlds) and the spare baseline added.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Canonical representatives of periodic classes -/

theorem abFrame_improvedDirection_self (I : Run P p S) (o : Fin 2) :
    abFrame I.plan.g (improvedDirection I o) o = 1 := by
  fin_cases o
  · show abFrame I.plan.g (improvedDirection I 0) 0 = 1
    simp only [improvedDirection, ↓reduceIte, abFrame_directionA]
    simp
  · show abFrame I.plan.g (improvedDirection I 1) 1 = 1
    simp only [improvedDirection, one_ne_zero, ↓reduceIte, abFrame_directionB]
    simp

theorem abFrame_periods_self (I : Run P p S) (o : Fin 2) (t : ℤ) :
    abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (t • I.periods o)) o = t := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  rw [R418.toPlane_zsmul, toPlane_periods, smul_smul, smul_smul, map_smul, Pi.smul_apply,
    abFrame_improvedDirection_self, smul_eq_mul, mul_one]
  field_simp

/-- The canonical representative of `x + t • period` is `x` when `x` has no component along the
period. -/
theorem normalizedPosition_add_periods (I : Run P p S) (o : Fin 2) (x : ℤ × ℤ) (t : ℤ)
    (hx : abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane x) o = 0) :
    Gauges.normalizedPosition I o (x + t • I.periods o) = x := by
  have h : abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (x + t • I.periods o)) o = t := by
    rw [R418.toPlane_add, smul_add, map_add, Pi.add_apply, hx, zero_add]
    exact abFrame_periods_self I o t
  have hc : (if o = 0 then (Gauges.periodCoordinates I (x + t • I.periods o)).1
      else (Gauges.periodCoordinates I (x + t • I.periods o)).2) = t := by
    fin_cases o
    · simpa only [Gauges.periodCoordinates, Fin.zero_eta, ↓reduceIte] using h
    · simpa only [Gauges.periodCoordinates, Fin.mk_one, one_ne_zero, ↓reduceIte] using h
  unfold Gauges.normalizedPosition
  rw [hc, Int.floor_intCast, add_sub_cancel_right]

/-- The canonical representative of the class of `x` modulo the period of orientation `o`. -/
theorem normalizedPosition_out (I : Run P p S) (o : Fin 2) (x : ℤ × ℤ)
    (hx : abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane x) o = 0) :
    Gauges.normalizedPosition I o (Quotient.out
      (QuotientAddGroup.mk x : (ℤ × ℤ) ⧸ AddSubgroup.zmultiples (I.periods o))) = x := by
  obtain ⟨t, ht⟩ := out_mk_eq (I.periods o) x
  rw [ht]
  exact normalizedPosition_add_periods I o x t hx

/-- The exact nominal origin of a copy with offset `0`, orientation `o` and class of `x`. -/
theorem nominalOrigin_of_class_eq (I : Run P p S) (o : Fin 2) (x : ℤ × ℤ)
    (r : RoadCopy I.periods I.plan.phaseSize) (h1 : r.1.2.1 = ⟨0, I.plan.phaseSize.pos⟩)
    (h2 : r.2 = if o = 0 then .inl (QuotientAddGroup.mk x) else .inr (QuotientAddGroup.mk x))
    (hx : abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane x) o = 0) :
    Gauges.nominalOrigin I r = x := by
  unfold Gauges.nominalOrigin Gauges.copyOrigin
  rw [h1, offsetVector_zero, add_zero, h2]
  fin_cases o
  · show Gauges.normalizedPosition I 0 (Quotient.out
      (QuotientAddGroup.mk x : (ℤ × ℤ) ⧸ AddSubgroup.zmultiples (I.periods 0))) = x
    exact normalizedPosition_out I 0 x hx
  · show Gauges.normalizedPosition I 1 (Quotient.out
      (QuotientAddGroup.mk x : (ℤ × ℤ) ⧸ AddSubgroup.zmultiples (I.periods 1))) = x
    exact normalizedPosition_out I 1 x hx

/-! ### The baselines -/

theorem nominalOrigin_baselineCopy_eq (I : Run P p S) (o : Fin 2) :
    Gauges.nominalOrigin I (baselineCopy I o) = 0 :=
  nominalOrigin_of_class_eq I o 0 (baselineCopy I o) rfl rfl
    (by rw [R418.toPlane_zero', smul_zero, map_zero, Pi.zero_apply])

theorem baselineCopy_phase (I : Run P p S) (o : Fin 2) (ω : I.Ω) :
    Gauges.phase I (baselineCopy I o) ω = ⟨0, I.plan.phaseSize.pos⟩ := by
  have h : (baselineCopy I o).1.2.2 ≠ RoadKind.wall := by
    change RoadKind.primary ≠ RoadKind.wall
    decide
  unfold Gauges.phase
  simp only [h, ↓reduceIte]

theorem spareCopy_phase (I : Run P p S) (o : Fin 2) (ω : I.Ω) :
    Gauges.phase I (spareCopy I o) ω = ⟨0, I.plan.phaseSize.pos⟩ := by
  have h : (spareCopy I o).1.2.2 ≠ RoadKind.wall := by
    change RoadKind.spare ≠ RoadKind.wall
    decide
  unfold Gauges.phase
  simp only [h, ↓reduceIte]

/-- The common primary baseline is the improved rule on its own completion's input. -/
theorem baselineRoad_eq (I : Run P p S) (o : Fin 2) (ω : I.Ω) :
    baselineRoad I o ω = P1.translateRoad (Recipes.Primary.improvedRule I o
      (World.input (Gauges.retained I (baselineKey o)) (baselineKey o)
        (Gauges.seedCopy I (baselineCopy I o) 0) 0 ω)) 0 := by
  have hw : Gauges.inputWorld I (baselineKey o) (baselineCopy I o) = baselineKey o :=
    inputWorld_self I _
  unfold baselineRoad Gauges.road
  rw [baselineCopy_phase]
  unfold Gauges.roadAtPhase
  rw [hw, nominalOrigin_baselineCopy_eq, offsetVector_zero, add_zero]
  fin_cases o
  · rfl
  · rfl

/-- The spare origin is `10 s` along the wall direction (exact under the side conditions). -/
theorem toPlane_spareOrigin (I : Run P p S) (hI : Closure.Improvement.Side I) (o : Fin 2) :
    (1 / (I.n : ℝ)) • toPlane (spareOrigin I o) =
      (10 * Recipes.Primary.slope I) • Roads.directionB (Recipes.Primary.geometry I o) := by
  have hPE := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  have hm : ((I.plan.phaseSize : ℕ) : ℝ) ≠ 0 := by
    have := I.plan.phaseSize.pos
    positivity
  unfold spareOrigin
  rw [R418.toPlane_zsmul, Recipes.Primary.toPlane_phaseStep I o hPE, smul_smul, smul_smul]
  congr 1
  push_cast
  rw [sNumerator_eq I hI]
  unfold Recipes.Primary.slope
  field_simp

theorem abFrame_directionB_geometry_self (I : Run P p S) (o : Fin 2) :
    abFrame I.plan.g (Roads.directionB (Recipes.Primary.geometry I o)) o = 0 := by
  fin_cases o
  · show abFrame I.plan.g (Roads.directionB (Recipes.Primary.geometry I 0)) 0 = 0
    simp only [Recipes.Primary.geometry, ↓reduceIte, abFrame_directionB]
    simp
  · show abFrame I.plan.g (Roads.directionB (Recipes.Primary.geometry I 1)) 1 = 0
    simp only [Recipes.Primary.geometry, one_ne_zero, ↓reduceIte,
      Recipes.Primary.directionB_swapGeometry, abFrame_directionA]
    simp

theorem nominalOrigin_spareCopy_eq (I : Run P p S) (hI : Closure.Improvement.Side I)
    (o : Fin 2) : Gauges.nominalOrigin I (spareCopy I o) = spareOrigin I o :=
  nominalOrigin_of_class_eq I o (spareOrigin I o) (spareCopy I o) rfl rfl
    (by rw [toPlane_spareOrigin I hI o, map_smul, Pi.smul_apply,
      abFrame_directionB_geometry_self, smul_zero])

/-- The common spare baseline is the improved rule on its own completion's input, translated
to `spareOrigin`. -/
theorem spareRoad_eq (I : Run P p S) (hI : Closure.Improvement.Side I) (o : Fin 2) (ω : I.Ω) :
    spareRoad I o ω = P1.translateRoad (Recipes.Primary.improvedRule I o
      (World.input (Gauges.retained I (spareKey o)) (spareKey o)
        (Gauges.seedCopy I (spareCopy I o) (spareOrigin I o)) (spareOrigin I o) ω))
      (spareOrigin I o) := by
  have hw : Gauges.inputWorld I (spareKey o) (spareCopy I o) = spareKey o :=
    inputWorld_self I _
  unfold spareRoad Gauges.road
  rw [spareCopy_phase]
  unfold Gauges.roadAtPhase
  rw [hw, nominalOrigin_spareCopy_eq I hI, offsetVector_zero, add_zero]
  fin_cases o
  · rfl
  · rfl

/-! ### The walls -/

theorem copyOrientation_wallCopy (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ)
    (j : ℤ) :
    Gauges.copyOrientation I (Gauges.wallCopy I (Gauges.worldKey kind o z) j) = o.rev := by
  unfold Gauges.copyOrientation Gauges.wallCopy
  rw [Gauges.orientation_worldKey]
  fin_cases o <;> rfl

theorem nominalOrigin_wallCopy (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ)
    (j : ℤ) :
    Gauges.nominalOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o z) j) =
      j • I.periods o := by
  have hj : abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (j • I.periods o)) o.rev = 0 := by
    have hn : (I.n : ℝ) ≠ 0 := by
      have := I.n.pos
      positivity
    rw [R418.toPlane_zsmul, toPlane_periods, smul_smul, smul_smul, map_smul, Pi.smul_apply]
    have h0 : abFrame I.plan.g (improvedDirection I o) o.rev = 0 := by
      fin_cases o
      · show abFrame I.plan.g (improvedDirection I 0) 1 = 0
        simp only [improvedDirection, ↓reduceIte, abFrame_directionA]
        simp
      · show abFrame I.plan.g (improvedDirection I 1) 0 = 0
        simp only [improvedDirection, one_ne_zero, ↓reduceIte, abFrame_directionB]
        simp
    rw [h0, smul_zero]
  refine nominalOrigin_of_class_eq I o.rev (j • I.periods o) _ rfl ?_ hj
  unfold Gauges.wallCopy
  rw [Gauges.orientation_worldKey]
  fin_cases o <;> rfl

theorem offsetVector_of_dvd (I : Run P p S) (z : ℤ × ℤ)
    (h1 : ((I.plan.phaseSize : ℕ) : ℤ) ∣ z.1) (h2 : ((I.plan.phaseSize : ℕ) : ℤ) ∣ z.2)
    (a : Fin (I.plan.phaseSize : ℕ)) :
    Gauges.offsetVector I z a =
      ((a : ℕ) : ℤ) • (z.1 / ((I.plan.phaseSize : ℕ) : ℤ), z.2 / ((I.plan.phaseSize : ℕ) : ℤ)) := by
  apply Prod.ext
  · change ((a : ℕ) : ℤ) * z.1 / ((I.plan.phaseSize : ℕ) : ℤ) =
      ((a : ℕ) : ℤ) * (z.1 / ((I.plan.phaseSize : ℕ) : ℤ))
    exact Int.mul_ediv_assoc _ h1
  · change ((a : ℕ) : ℤ) * z.2 / ((I.plan.phaseSize : ℕ) : ℤ) =
      ((a : ℕ) : ℤ) * (z.2 / ((I.plan.phaseSize : ℕ) : ℤ))
    exact Int.mul_ediv_assoc _ h2

/-- The lattice displacement of wall `j` of any world of orientation `o`, at phase `a`. Road
positions are absolute, so it does not depend on the world's start. -/
theorem wallDisplacement_eq (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ) (j : ℤ)
    (h : Recipes.Primary.PhaseExact I o) (a : Fin (I.plan.phaseSize : ℕ)) :
    Gauges.nominalOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o z) j) +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
          (Gauges.wallCopy I (Gauges.worldKey kind o z) j))) a =
      j • I.periods o + ((a : ℕ) : ℤ) • Recipes.Primary.phaseStep I o := by
  rw [nominalOrigin_wallCopy, copyOrientation_wallCopy]
  have hw : I.periods o.rev = Recipes.Primary.wallPeriod I o := rfl
  rw [hw, offsetVector_of_dvd I _ h.1 h.2]
  rfl

theorem frame_directionA_transverse (I : Run P p S) (o : Fin 2) :
    I.plan.g.frame (Roads.directionA (Recipes.Primary.geometry I o)) (Gauges.transverse o) =
      (I.plan.g.s : ℝ) := by
  fin_cases o
  · show I.plan.g.frame (Roads.directionA (Recipes.Primary.geometry I 0)) 1 = _
    simp [Recipes.Primary.geometry, Roads.frame_directionA]
  · show I.plan.g.frame (Roads.directionA (Recipes.Primary.geometry I 1)) 0 = _
    simp [Recipes.Primary.geometry, Recipes.Primary.directionA_swapGeometry,
      Roads.frame_directionB]

theorem frame_directionB_transverse (I : Run P p S) (o : Fin 2) :
    I.plan.g.frame (Roads.directionB (Recipes.Primary.geometry I o)) (Gauges.transverse o) = 1 := by
  fin_cases o
  · show I.plan.g.frame (Roads.directionB (Recipes.Primary.geometry I 0)) 1 = _
    simp [Recipes.Primary.geometry, Roads.frame_directionB]
  · show I.plan.g.frame (Roads.directionB (Recipes.Primary.geometry I 1)) 0 = _
    simp [Recipes.Primary.geometry, Recipes.Primary.directionB_swapGeometry,
      Roads.frame_directionA]

/-- The height offset of wall `j` in a world of orientation `o` with start `i • period`:
`θ_j − i s = j s + φ_j/m − i s` (improvement:worlds:eq1). -/
theorem wallHeight_eq (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i j : ℤ)
    (h : Recipes.Primary.PhaseExact I o) (ω : I.Ω) :
    wallHeight I (Gauges.worldKey kind o (i • I.periods o)) j ω =
      (j : ℝ) * Recipes.Primary.slope I +
        ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) j) ω :
          ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) - (i : ℝ) * Recipes.Primary.slope I := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  have hm : ((I.plan.phaseSize : ℕ) : ℝ) ≠ 0 := by
    have := I.plan.phaseSize.pos
    positivity
  set a := Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) j) ω
    with ha
  have hdisp : toPlane (Gauges.displacement I
      (Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) j) ω) -
      toPlane (Gauges.origin (Gauges.worldKey kind o (i • I.periods o))) =
      (j : ℝ) • toPlane (Recipes.Primary.improvedPeriod I o) +
        (((a : ℕ) : ℤ) : ℝ) • toPlane (Recipes.Primary.phaseStep I o) -
        (i : ℝ) • toPlane (Recipes.Primary.improvedPeriod I o) := by
    unfold Gauges.displacement
    rw [← ha, wallDisplacement_eq I kind o _ j h a, Gauges.origin_worldKey, R418.toPlane_add,
      R418.toPlane_zsmul, R418.toPlane_zsmul, R418.toPlane_zsmul]
    rfl
  unfold wallHeight
  change I.plan.g.frame ((1 / (I.n : ℝ)) • (toPlane (Gauges.displacement I
      (Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) j) ω) -
      toPlane (Gauges.origin (Gauges.worldKey kind o (i • I.periods o)))))
      (Gauges.transverse (Gauges.orientation (Gauges.worldKey kind o (i • I.periods o)))) = _
  rw [hdisp, Gauges.orientation_worldKey, Recipes.Primary.toPlane_improvedPeriod,
    Recipes.Primary.toPlane_phaseStep I o h]
  simp only [smul_sub, smul_add, smul_smul, map_sub, map_add, map_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, frame_directionA_transverse,
    frame_directionB_transverse, Recipes.Primary.slope]
  push_cast
  field_simp

/-- Wall `j` of a world with start `z`, at the fixed phase `a`, is the wall rule on its
translated world input, translated back. -/
theorem wall_roadAtPhase (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ) (j : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    Gauges.roadAtPhase I (Gauges.worldKey kind o z)
        (Gauges.wallCopy I (Gauges.worldKey kind o z) j) a ω =
      P1.translateRoad (Recipes.Primary.wallRule I o
        (World.input (Gauges.retained I (Gauges.worldKey kind o z)) (Gauges.worldKey kind o z)
          (Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey kind o z) j)
            (Gauges.nominalOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o z) j) +
              Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
                (Gauges.wallCopy I (Gauges.worldKey kind o z) j))) a))
          (Gauges.nominalOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o z) j) +
            Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
              (Gauges.wallCopy I (Gauges.worldKey kind o z) j))) a) ω))
        (Gauges.nominalOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o z) j) +
          Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
            (Gauges.wallCopy I (Gauges.worldKey kind o z) j))) a) := by
  have hw : Gauges.inputWorld I (Gauges.worldKey kind o z)
      (Gauges.wallCopy I (Gauges.worldKey kind o z) j) = Gauges.worldKey kind o z :=
    inputWorld_self I _
  unfold Gauges.roadAtPhase
  rw [hw]
  fin_cases o
  · have h2 : (Gauges.wallCopy I (Gauges.worldKey kind 0 z) j).2 =
        .inr ((j • I.periods 0 : ℤ × ℤ) : RoadPosition (I.periods 1)) := by
      unfold Gauges.wallCopy
      rw [Gauges.orientation_worldKey]
      rfl
    simp only [Fin.zero_eta, Fin.isValue]
    rw [h2]
    rfl
  · have h2 : (Gauges.wallCopy I (Gauges.worldKey kind 1 z) j).2 =
        .inl ((j • I.periods 1 : ℤ × ℤ) : RoadPosition (I.periods 0)) := by
      unfold Gauges.wallCopy
      rw [Gauges.orientation_worldKey]
      rfl
    simp only [Fin.mk_one, Fin.isValue]
    rw [h2]
    rfl

/-- The nominal position of wall `j` at phase `a`: `jA + (φ/m) B = j A' + (j s + φ/m) B`. -/
theorem wallDisplacement_nominal (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ)
    (j : ℤ) (h : Recipes.Primary.PhaseExact I o) (a : Fin (I.plan.phaseSize : ℕ)) :
    (1 / (I.n : ℝ)) • toPlane (Gauges.nominalOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o z) j) +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
          (Gauges.wallCopy I (Gauges.worldKey kind o z) j))) a) =
      (j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
        ((j : ℝ) * Recipes.Primary.slope I + ((a : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
          Roads.directionB (Recipes.Primary.geometry I o) := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  have hm : ((I.plan.phaseSize : ℕ) : ℝ) ≠ 0 := by
    have := I.plan.phaseSize.pos
    positivity
  have hA := slopedFrame_symm_baseline (Recipes.Primary.geometry I o)
  have hB := slopedFrame_symm_vertical (Recipes.Primary.geometry I o)
  rw [hB, Recipes.Primary.geometry_s_real] at hA
  have hsym : (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) =
      Roads.directionA (Recipes.Primary.geometry I o) -
        Recipes.Primary.slope I • Roads.directionB (Recipes.Primary.geometry I o) := by
    rw [← hA]
    abel
  rw [wallDisplacement_eq I kind o z j h a, hsym, R418.toPlane_add, R418.toPlane_zsmul,
    R418.toPlane_zsmul]
  change (1 / (I.n : ℝ)) • ((j : ℝ) • toPlane (Recipes.Primary.improvedPeriod I o) +
      (((a : ℕ) : ℤ) : ℝ) • toPlane (Recipes.Primary.phaseStep I o)) = _
  rw [Recipes.Primary.toPlane_improvedPeriod, Recipes.Primary.toPlane_phaseStep I o h]
  push_cast
  match_scalars
  · field_simp
  · field_simp
    ring

/-! ### Tracking transferred to the world -/

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem ae_wallInput_tracking (I : Run P p S) (hPF : IsIIDWeights P F) (o : Fin 2)
    (w : WorldKey) (T : Set Edge) (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) :
    ∀ᵐ ω ∂I.Q F, ∀ u : ℝ,
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Recipes.Primary.wallRule I o (World.input T w r z ω)) u -
        (Recipes.Primary.wallRule I o (World.input T w r z ω)).1.2 u •
          Roads.directionB (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000 := by
  let := I.U.sampleMeasurable
  have hmp := World.measurePreserving_translated_input (U := I.U) (d := I.periods)
    (m := I.plan.phaseSize) hPF T w r z
  have h := Recipes.Primary.ae_wallRule_tracking I o
  rw [← hmp.map_eq] at h
  exact ae_of_ae_map hmp.measurable.aemeasurable h

theorem ae_improvedInput_tracking (I : Run P p S) (hPF : IsIIDWeights P F) (o : Fin 2)
    (w : WorldKey) (T : Set Edge) (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) :
    ∀ᵐ ω ∂I.Q F, ∀ u : ℝ,
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Recipes.Primary.improvedRule I o (World.input T w r z ω)) u -
        (Recipes.Primary.improvedRule I o (World.input T w r z ω)).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000 := by
  let := I.U.sampleMeasurable
  have hmp := World.measurePreserving_translated_input (U := I.U) (d := I.periods)
    (m := I.plan.phaseSize) hPF T w r z
  have h := Recipes.Primary.ae_improvedRule_tracking I o
  rw [← hmp.map_eq] at h
  exact ae_of_ae_map hmp.measurable.aemeasurable h

/-- Tracking of the common primary baseline along `A`. -/
theorem ae_baseline_tracking (I : Run P p S) (hPF : IsIIDWeights P F) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ u : ℝ,
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint (baselineRoad I o ω) u -
        (baselineRoad I o ω).1.2 u • Roads.directionA (Recipes.Primary.geometry I o))‖ ≤
        Recipes.Primary.slope I / 1000 := by
  filter_upwards [ae_improvedInput_tracking I hPF o (baselineKey o)
    (Gauges.retained I (baselineKey o)) (Gauges.seedCopy I (baselineCopy I o) 0) 0] with ω hω u
  rw [baselineRoad_eq, P1.translateRoad_zero]
  exact hω u

/-- Tracking of the common spare baseline along `A`, at height `10 s`. -/
theorem ae_spare_tracking (I : Run P p S) (hPF : IsIIDWeights P F)
    (hI : Closure.Improvement.Side I) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ u : ℝ,
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint (spareRoad I o ω) u -
        ((spareRoad I o ω).1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
          (10 * Recipes.Primary.slope I) • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000 := by
  filter_upwards [ae_improvedInput_tracking I hPF o (spareKey o)
    (Gauges.retained I (spareKey o)) (Gauges.seedCopy I (spareCopy I o) (spareOrigin I o))
    (spareOrigin I o)] with ω hω u
  rw [spareRoad_eq I hI, P1.walkPoint_translate, P1.translateRoad_clock, smul_add,
    toPlane_spareOrigin I hI o]
  have he : ∀ (x c d : Plane) (t : ℝ), x + c - (t • d + c) = x - t • d := by
    intro x c d t
    abel
  rw [he]
  exact hω u

/-- Tracking of every phased wall of a world of orientation `o` and start `z`, around
`j A' + θ_j B`, `θ_j = j s + φ_j/m`. -/
theorem ae_wall_tracking (I : Run P p S) (hPF : IsIIDWeights P F) (o : Fin 2)
    (kind : WorldKind) (z : ℤ × ℤ) (h : Recipes.Primary.PhaseExact I o) :
    ∀ᵐ ω ∂I.Q F, ∀ (j : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Links.wall I (Gauges.worldKey kind o z) j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((j : ℝ) * Recipes.Primary.slope I +
            ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o z) j) ω : ℕ) : ℝ) /
              ((I.plan.phaseSize : ℕ) : ℝ)) • Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey kind o z) j ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000 := by
  have hall : ∀ᵐ ω ∂I.Q F, ∀ (j : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint
          (Recipes.Primary.wallRule I o (World.input
            (Gauges.retained I (Gauges.worldKey kind o z)) (Gauges.worldKey kind o z)
            (Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey kind o z) j)
              (Gauges.nominalOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o z) j) +
                Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
                  (Gauges.wallCopy I (Gauges.worldKey kind o z) j))) a))
            (Gauges.nominalOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o z) j) +
              Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
                (Gauges.wallCopy I (Gauges.worldKey kind o z) j))) a) ω)) u -
        (Recipes.Primary.wallRule I o (World.input
            (Gauges.retained I (Gauges.worldKey kind o z)) (Gauges.worldKey kind o z)
            (Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey kind o z) j)
              (Gauges.nominalOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o z) j) +
                Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
                  (Gauges.wallCopy I (Gauges.worldKey kind o z) j))) a))
            (Gauges.nominalOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o z) j) +
              Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
                (Gauges.wallCopy I (Gauges.worldKey kind o z) j))) a) ω)).1.2 u •
          Roads.directionB (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000 := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro a
    exact ae_wallInput_tracking I hPF o _ _ _ _
  filter_upwards [hall] with ω hω j u
  set a := Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o z) j) ω with ha
  have hk := hω j a u
  have hroad : Links.wall I (Gauges.worldKey kind o z) j ω = Gauges.roadAtPhase I
      (Gauges.worldKey kind o z) (Gauges.wallCopy I (Gauges.worldKey kind o z) j) a ω := rfl
  rw [hroad, wall_roadAtPhase I kind o z j a ω, P1.walkPoint_translate, P1.translateRoad_clock,
    smul_add, wallDisplacement_nominal I kind o z j h a]
  have he : ∀ (x c d : Plane) (t : ℝ), x + c - (c + t • d) = x - t • d := by
    intro x c d t
    abel
  rw [he]
  exact hk

/-! ### I6 -/

/-- **I6.** Almost surely every canonical primary cut is an actual meeting in its window. -/
theorem ae_cutHit (I : Run P p S) (hPF : IsIIDWeights P F) (hI : Closure.Improvement.Side I)
    (o : Fin 2) : ∀ᵐ ω ∂I.Q F, ∀ i, CutHit I o i ω := by
  have h := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  filter_upwards [ae_baseline_tracking I hPF o,
    ae_wall_tracking I hPF o WorldKind.primary 0 h] with ω hR hW i
  have hn : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n.pos
  have hW' : ∀ (j : ℤ) (u : ℝ), ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (primaryWall I o j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          wallHeight I (primaryKey o) j ω • Roads.directionB (Recipes.Primary.geometry I o) +
          (primaryWall I o j ω).1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000 := by
    intro j u
    have hh := wallHeight_eq I WorldKind.primary o 0 j h ω
    rw [zero_smul, Int.cast_zero, zero_mul, sub_zero] at hh
    change ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (Links.wall I (Gauges.worldKey WorldKind.primary o 0) j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          wallHeight I (Gauges.worldKey WorldKind.primary o 0) j ω •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey WorldKind.primary o 0) j ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤ _
    rw [hh]
    exact hW j u
  have hM := (primaryMeetings_of_sourceTracking (Recipes.Primary.geometry I o) (baselineRoad I o ω)
    (fun j => primaryWall I o j ω) (I.n : ℝ) (Recipes.Primary.slope I / 1000) hn
    (fun j => wallHeight I (primaryKey o) j ω) hR hW').nonempty i
  rw [Recipes.Primary.geometry_s_real, abs_of_nonneg (Recipes.Primary.slope_nonneg I)] at hM
  simpa only [CutHit, Recipes.Primary.cutRadius, Recipes.Primary.heightRadius] using hM

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
