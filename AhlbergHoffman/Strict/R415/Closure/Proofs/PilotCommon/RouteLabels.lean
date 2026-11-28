/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon.TripChain
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon.CommonRoute
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Interpolation
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Tracking
import Mathlib.Tactic

/-! # The labels of the common route and their registrations

In a world `W` of orientation `o` started at `i' • period`, with exact phases:
* the absolute start column is `i'` (`absoluteStartColumn_worldKey`);
* the label of cut `n` of wall `j` is registered at `(j − i', ⌈n − a/m − 1/2⌉)`
  (`registration_wallLabel`);
* the label of cut `c` of the upper comparison road at height `y` is registered at `(c − i', y)`
  (`registration_upperLabel`);
* the phased reference at `z` is cut `⌈z₂ + a/m − φ/m − 1/2⌉` of wall `z₁ + i'`, where `φ` is that
  wall's phase (`phasedReference_eq`). It is registered at `(z₁, z₂)` or `(z₁, z₂ − 1)`
  (`reference_row_bounds`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem rev_eq_transverse (o : Fin 2) : o.rev = Gauges.transverse o := by
  fin_cases o <;> rfl

theorem ceil_intCast_sub_half (k : ℤ) : ⌈(k : ℝ) - 1 / 2⌉ = k := by
  rw [sub_eq_add_neg, Int.ceil_intCast_add]
  norm_num

theorem absoluteStartColumn_worldKey (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ) :
    Gauges.absoluteStartColumn I (Gauges.worldKey kind o (i' • I.periods o)) = i' := by
  unfold Gauges.absoluteStartColumn
  rw [Gauges.originColumn_worldKey_period, Int.floor_intCast_add]
  norm_num

theorem abFrame_phaseStep (I : Run P p S) (o : Fin 2) (h : Recipes.Primary.PhaseExact I o) :
    abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (Recipes.Primary.phaseStep I o)) =
      (1 / ((I.plan.phaseSize : ℕ) : ℝ)) • Pi.single (Gauges.transverse o) 1 := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  rw [Recipes.Primary.toPlane_phaseStep I o h, smul_smul, map_smul,
    PilotPrimary.abFrame_directionB_geometry]
  congr 1
  field_simp

/-- The mesh point of `j • A + n • B + φ • (B/m)`. -/
theorem meshPoint_combo (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' j n φ : ℤ)
    (h : Recipes.Primary.PhaseExact I o) :
    Gauges.meshPoint I (Gauges.worldKey kind o (i' • I.periods o))
      (toPlane (j • I.periods o + n • I.periods o.rev + φ • Recipes.Primary.phaseStep I o)) =
      ((j : ℝ) - i', (n : ℝ) + (φ : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) := by
  have e : (1 / (I.n : ℝ)) • toPlane (j • I.periods o + n • I.periods o.rev +
      φ • Recipes.Primary.phaseStep I o) =
      (1 / (I.n : ℝ)) • toPlane (j • I.periods o) + (1 / (I.n : ℝ)) • toPlane (n • I.periods o.rev) +
        (φ : ℝ) • ((1 / (I.n : ℝ)) • toPlane (Recipes.Primary.phaseStep I o)) := by
    rw [R418.toPlane_add, R418.toPlane_add, R418.toPlane_zsmul φ]
    module
  rw [PilotPrimary.meshPoint_worldKey_period, e, map_add, map_add,
    PilotPrimary.abFrame_periods_vec, PilotPrimary.abFrame_periods_vec, map_smul,
    abFrame_phaseStep I o h, rev_eq_transverse]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (PilotPrimary.transverse_ne_self o),
    Pi.single_eq_of_ne (PilotPrimary.transverse_ne_self o).symm, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  ext <;> simp only
  ring

theorem phaseFraction_eq (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) :
    Gauges.phaseFraction I a = ((a : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) := rfl

/-- **The registration of a wall label.** -/
theorem registration_wallLabel (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (j n : ℤ) (h : Recipes.Primary.PhaseExact I o) :
    Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o),
      Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j, n, 0) =
      (j - i', ⌈(n : ℝ) - Gauges.phaseFraction I a - 1 / 2⌉) := by
  have hp : Gauges.nominalPoint I (Gauges.worldKey kind o (i' • I.periods o),
      Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j, n, 0) =
      toPlane (j • I.periods o + n • I.periods o.rev + (0 : ℤ) • Recipes.Primary.phaseStep I o) := by
    unfold Gauges.nominalPoint
    rw [PilotPrimary.nominalOrigin_wallCopy, PilotPrimary.copyOrientation_wallCopy, zero_smul,
      add_zero]
  unfold Gauges.registration
  simp only [labelWorld]
  rw [hp, meshPoint_combo I kind o i' j n 0 h]
  simp only [Int.cast_zero, zero_div, add_zero]
  rw [show ((j : ℝ) - i') = ((j - i' : ℤ) : ℝ) by push_cast; ring, ceil_intCast_sub_half]

theorem copyOrigin_upper (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (y : ℤ) :
    Gauges.copyOrigin I (upperComparisonCopy I (Gauges.worldKey kind o (i' • I.periods o)) a y) =
      y • I.periods o.rev := by
  have h := PilotPrimary.nominalOrigin_of_class_eq I o (y • I.periods o.rev)
    ((Gauges.worldKey kind o (i' • I.periods o), ⟨0, I.plan.phaseSize.pos⟩, RoadKind.comparison),
      (upperComparisonCopy I (Gauges.worldKey kind o (i' • I.periods o)) a y).2) rfl ?_ ?_
  · unfold Gauges.nominalOrigin at h
    rw [PilotPrimary.offsetVector_zero, add_zero] at h
    exact h
  · unfold upperComparisonCopy
    rw [Gauges.orientation_worldKey]
    fin_cases o <;> rfl
  · rw [PilotPrimary.abFrame_periods_vec, rev_eq_transverse]
    simp [Pi.single_eq_of_ne (PilotPrimary.transverse_ne_self o).symm]

theorem copyOrientation_upper (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (y : ℤ) :
    Gauges.copyOrientation I
      (upperComparisonCopy I (Gauges.worldKey kind o (i' • I.periods o)) a y) = o := by
  unfold upperComparisonCopy Gauges.copyOrientation
  rw [Gauges.orientation_worldKey]
  fin_cases o <;> rfl

theorem nominalOrigin_upper (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (y : ℤ) (h : Recipes.Primary.PhaseExact I o) :
    Gauges.nominalOrigin I (upperComparisonCopy I (Gauges.worldKey kind o (i' • I.periods o)) a y) =
      y • I.periods o.rev + ((a : ℕ) : ℤ) • Recipes.Primary.phaseStep I o := by
  unfold Gauges.nominalOrigin
  rw [copyOrigin_upper]
  congr 1
  have hw : I.periods (Gauges.transverse (Gauges.orientation
      (upperComparisonCopy I (Gauges.worldKey kind o (i' • I.periods o)) a y).1.1)) =
      Recipes.Primary.wallPeriod I o := by
    show I.periods (Gauges.transverse (Gauges.orientation
      (Gauges.worldKey kind o (i' • I.periods o)))) = _
    rw [Gauges.orientation_worldKey, ← rev_eq_transverse]
    rfl
  rw [hw, PilotPrimary.offsetVector_of_dvd I _ h.1 h.2]
  rfl

/-- **The registration of an upper comparison label.** -/
theorem registration_upperLabel (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (y c : ℤ) (h : Recipes.Primary.PhaseExact I o) :
    Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o),
      upperComparisonCopy I (Gauges.worldKey kind o (i' • I.periods o)) a y, c, 0) =
      (c - i', y) := by
  have hp : Gauges.nominalPoint I (Gauges.worldKey kind o (i' • I.periods o),
      upperComparisonCopy I (Gauges.worldKey kind o (i' • I.periods o)) a y, c, 0) =
      toPlane (c • I.periods o + y • I.periods o.rev +
        ((a : ℕ) : ℤ) • Recipes.Primary.phaseStep I o) := by
    unfold Gauges.nominalPoint
    rw [nominalOrigin_upper I kind o i' a y h, copyOrientation_upper]
    congr 1
    abel
  unfold Gauges.registration
  simp only [labelWorld]
  rw [hp, meshPoint_combo I kind o i' c y _ h, phaseFraction_eq]
  apply Prod.ext
  · show ⌈(c : ℝ) - i' - 1 / 2⌉ = c - i'
    rw [show ((c : ℝ) - i') = ((c - i' : ℤ) : ℝ) by push_cast; ring, ceil_intCast_sub_half]
  · show ⌈(y : ℝ) + (((a : ℕ) : ℤ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) -
      ((a : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) - 1 / 2⌉ = y
    rw [show (y : ℝ) + (((a : ℕ) : ℤ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) -
      ((a : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) - 1 / 2 = (y : ℝ) - 1 / 2 by push_cast; ring,
      ceil_intCast_sub_half]

/-- **The phased reference as a function of its wall's phase.** -/
theorem phasedReference_eq (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) (ω : I.Ω) (h : Recipes.Primary.PhaseExact I o) :
    phasedReference I (Gauges.worldKey kind o (i' • I.periods o)) a z ω =
      (Gauges.worldKey kind o (i' • I.periods o),
        Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) (z.1 + i'),
        ⌈(z.2 : ℝ) + Gauges.phaseFraction I a -
          ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o))
            (z.1 + i')) ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) - 1 / 2⌉, 0) := by
  unfold phasedReference
  rw [absoluteStartColumn_worldKey]
  have hd : Gauges.displacement I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o))
      (z.1 + i')) ω = (z.1 + i') • I.periods o + (0 : ℤ) • I.periods o.rev +
        ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o))
          (z.1 + i')) ω : ℕ) : ℤ) • Recipes.Primary.phaseStep I o := by
    unfold Gauges.displacement
    rw [PilotPrimary.wallDisplacement_eq I kind o _ (z.1 + i') h, zero_smul, add_zero]
  simp only
  rw [hd, meshPoint_combo I kind o i' _ 0 _ h]
  simp only [Int.cast_zero, zero_add, Int.cast_natCast]

/-- The registered row of a phased reference is its index row or one below. -/
theorem reference_row_bounds (z2 : ℤ) (pf β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    z2 - 1 ≤ ⌈((⌈(z2 : ℝ) + pf - β - 1 / 2⌉ : ℤ) : ℝ) - pf - 1 / 2⌉ ∧
      ⌈((⌈(z2 : ℝ) + pf - β - 1 / 2⌉ : ℤ) : ℝ) - pf - 1 / 2⌉ ≤ z2 := by
  have h1 := Int.le_ceil ((z2 : ℝ) + pf - β - 1 / 2)
  have h2 := Int.ceil_lt_add_one ((z2 : ℝ) + pf - β - 1 / 2)
  set n := ⌈(z2 : ℝ) + pf - β - 1 / 2⌉
  have h3 := Int.le_ceil ((n : ℝ) - pf - 1 / 2)
  have h4 := Int.ceil_lt_add_one ((n : ℝ) - pf - 1 / 2)
  set r := ⌈(n : ℝ) - pf - 1 / 2⌉
  have u1 : ((z2 - 2 : ℤ) : ℝ) < r := by push_cast; linarith
  have u2 : (r : ℝ) < ((z2 + 1 : ℤ) : ℝ) := by push_cast; linarith
  have v1 : z2 - 2 < r := by exact_mod_cast u1
  have v2 : r < z2 + 1 := by exact_mod_cast u2
  omega

theorem phase_div_bounds (I : Run P p S) (φ : Fin (I.plan.phaseSize : ℕ)) :
    0 ≤ ((φ : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) ∧
      ((φ : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) < 1 := by
  have hm : (0 : ℝ) < ((I.plan.phaseSize : ℕ) : ℝ) := by exact_mod_cast I.plan.phaseSize.pos
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hm]
  exact_mod_cast φ.isLt

theorem preservedCopy_phase (I : Run P p S) (o b : Fin 2) (ω : I.Ω) :
    Gauges.phase I (preservedCopy I o b) ω = ⟨0, I.plan.phaseSize.pos⟩ := by
  unfold preservedCopy
  split_ifs
  · exact PilotPrimary.baselineCopy_phase I o ω
  · exact PilotPrimary.spareCopy_phase I o ω

theorem upperCopy_phase (I : Run P p S) (w : WorldKey) (a : Fin (I.plan.phaseSize : ℕ)) (y : ℤ)
    (ω : I.Ω) : Gauges.phase I (upperComparisonCopy I w a y) ω = ⟨0, I.plan.phaseSize.pos⟩ := by
  have h : (upperComparisonCopy I w a y).1.2.2 ≠ RoadKind.wall := by
    change RoadKind.comparison ≠ RoadKind.wall
    decide
  unfold Gauges.phase
  simp only [h, ↓reduceIte]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon
