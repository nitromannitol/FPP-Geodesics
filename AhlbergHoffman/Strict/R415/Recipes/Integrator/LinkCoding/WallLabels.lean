/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.WallGeometry

/-! # Marked canonical labels and the actual gauge references

These equalities identify the actual gauge formula before any moment estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

def markedLabel (I : Run P p S) (w : WorldKey) (z : ℤ × ℤ) : I.Λ :=
  (w, Gauges.wallCopy I w z.1, z.2, 0)

theorem meshPoint_lattice_zero_origin (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (x : ℤ × ℤ) :
    Gauges.meshPoint I (Gauges.worldKey kind o 0) (toPlane x) =
      if o = 0 then Gauges.periodCoordinates I x else (Gauges.periodCoordinates I x).swap := by
  simp only [Gauges.meshPoint, Gauges.origin_worldKey, Gauges.orientation_worldKey]
  have h0 : toPlane (0 : ℤ × ℤ) = (0 : Plane) := by ext i; fin_cases i <;> simp [toPlane]
  fin_cases o <;> simp [Gauges.periodCoordinates, Gauges.transverse, h0]

theorem nominalPoint_markedLabel (I : Run P p S) (w : WorldKey) (z : ℤ × ℤ) :
    Gauges.nominalPoint I (markedLabel I w z) =
      toPlane (z.1 • I.periods (Gauges.orientation w) +
        z.2 • I.periods (Gauges.transverse (Gauges.orientation w))) := by
  exact congrArg toPlane (congrArg₂ (· + ·) (nominalOrigin_wallCopy I w z.1)
    (congrArg (fun o => z.2 • I.periods o) (copyOrientation_wallCopy I w z.1)))

theorem meshPoint_markedLabel (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ) :
    Gauges.meshPoint I (Gauges.worldKey kind o 0)
      (Gauges.nominalPoint I (markedLabel I (Gauges.worldKey kind o 0) z)) =
      ((z.1 : ℝ), (z.2 : ℝ)) := by
  rw [nominalPoint_markedLabel, Gauges.orientation_worldKey, meshPoint_lattice_zero_origin,
    periodCoordinates_add, periodCoordinates_zsmul, periodCoordinates_zsmul,
    periodCoordinates_periods, periodCoordinates_periods]
  fin_cases o <;> simp [Gauges.transverse, zsmul_eq_mul]

/-- The mesh-dependent integer row carry of the nearest registration. -/
def registrationShift (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) : ℤ :=
  ⌈-Gauges.phaseFraction I a - 1/2⌉

/-- Registered mesh index of the fixed marked physical label z. -/
def registeredIndex (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1, z.2 + registrationShift I a)

theorem registration_markedLabel (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) :
    Gauges.registration I a (markedLabel I (Gauges.worldKey kind o 0) z) =
      registeredIndex I a z := by
  change (⌈(Gauges.meshPoint I (Gauges.worldKey kind o 0)
      (Gauges.nominalPoint I (markedLabel I (Gauges.worldKey kind o 0) z))).1 - 1/2⌉,
    ⌈(Gauges.meshPoint I (Gauges.worldKey kind o 0)
      (Gauges.nominalPoint I (markedLabel I (Gauges.worldKey kind o 0) z))).2 -
      Gauges.phaseFraction I a - 1/2⌉) = _
  rw [meshPoint_markedLabel]
  have hc (k : ℤ) : ⌈(k : ℝ) - 1/2⌉ = k := by
    rw [sub_eq_add_neg, Int.ceil_intCast_add]
    norm_num
  change (⌈(z.1 : ℝ) - 1/2⌉, ⌈(z.2 : ℝ) - Gauges.phaseFraction I a - 1/2⌉) = _
  rw [hc, show (z.2 : ℝ) - Gauges.phaseFraction I a - 1/2 =
    (z.2 : ℝ) + (-Gauges.phaseFraction I a - 1/2) by ring, Int.ceil_intCast_add]
  rfl

theorem registration_zero_markedLabel (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (z : ℤ × ℤ) :
    Gauges.registration I ⟨0, I.plan.phaseSize.pos⟩
      (markedLabel I (Gauges.worldKey kind o 0) z) = z := by
  rw [registration_markedLabel]
  simp only [registeredIndex, registrationShift, Gauges.phaseFraction, Nat.cast_zero,
    zero_div, neg_zero, zero_sub]
  norm_num

theorem meshPoint_wallOrigin (I : Run P p S) (kind : WorldKind) (o : Fin 2) (j : ℤ) :
    Gauges.meshPoint I (Gauges.worldKey kind o 0)
      (toPlane (Gauges.nominalOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o 0) j))) =
      ((j : ℝ), 0) := by
  rw [nominalOrigin_wallCopy, Gauges.orientation_worldKey, meshPoint_lattice_zero_origin,
    periodCoordinates_zsmul, periodCoordinates_periods]
  fin_cases o <;> simp [zsmul_eq_mul]

theorem phaseFraction_bounds (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) :
    0 ≤ Gauges.phaseFraction I a ∧ Gauges.phaseFraction I a < 1 := by
  have hm : (0 : ℝ) < I.plan.phaseSize := by positivity
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hm.le
  · exact (div_lt_one hm).mpr (by exact_mod_cast a.isLt)

theorem registrationShift_bounds (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) :
    -1 ≤ registrationShift I a ∧ registrationShift I a ≤ 0 := by
  have hb := phaseFraction_bounds I a
  constructor
  · have h : (-2 : ℤ) < registrationShift I a := Int.lt_ceil.mpr (by linarith only [hb.2])
    omega
  · exact Int.ceil_le.mpr (by linarith only [hb.1])

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
