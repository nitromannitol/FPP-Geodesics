/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.GaugeLocality
import Mathlib.Tactic

/-! # The phased reference is at the nearest marked height

The phased reference is the marked cut `k` of the wall through the window's column, read at that
wall's actual phase displacement `y`. Its phased nominal point is `y` moved by `k` wall periods,
which in the world's mesh raises the row coordinate by exactly `k` (the wall period is the
transverse lattice period). With `k = ⌈z₂ + a/m - y₂ - 1/2⌉`, the reference's row is within `1/2`
of the mesh row `z₂ + a/m`, ties included.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem transverse_ne (o : Fin 2) : Gauges.transverse o ≠ o := by
  fin_cases o <;> decide

/-- The mesh point moved by whole lattice periods. -/
theorem meshPoint_add_period (I : Run P p S) (w : WorldKey) (x : Plane) (k : ℤ) (o' : Fin 2) :
    Gauges.meshPoint I w (x + toPlane (k • I.periods o')) =
      ((Gauges.meshPoint I w x).1 +
          (k : ℝ) * (Pi.single o' (1 : ℝ) : Fin 2 → ℝ) (Gauges.orientation w),
        (Gauges.meshPoint I w x).2 +
          (k : ℝ) * (Pi.single o' (1 : ℝ) : Fin 2 → ℝ) (Gauges.transverse (Gauges.orientation w))) := by
  have e : (1 / (I.n : ℝ)) • (x + toPlane (k • I.periods o') - toPlane (Gauges.origin w)) =
      (1 / (I.n : ℝ)) • (x - toPlane (Gauges.origin w)) +
        (k : ℝ) • ((1 / (I.n : ℝ)) • toPlane (I.periods o')) := by
    rw [R418.toPlane_zsmul, smul_comm (k : ℝ) (1 / (I.n : ℝ)) (toPlane (I.periods o')),
      ← smul_add]
    congr 1
    abel
  have hk : abFrame I.plan.g ((k : ℝ) • ((1 / (I.n : ℝ)) • toPlane (I.periods o'))) =
      (k : ℝ) • (Pi.single o' (1 : ℝ) : Fin 2 → ℝ) := by
    rw [map_smul, abFrame_period]
  simp only [Gauges.meshPoint, e, map_add, hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **The phased reference row is within `1/2` of the mesh row.** -/
theorem phasedReference_nearest (I : Run P p S) (w : WorldKey) (a : Fin (I.plan.phaseSize : ℕ))
    (z : ℤ × ℤ) (ω : I.Ω) :
    |(Gauges.meshPoint I w (Closure.Improvement.phasedNominalPoint I
        (Closure.Improvement.phasedReference I w a z ω) ω)).2 -
      ((z.2 : ℝ) + Gauges.phaseFraction I a)| ≤ 1/2 := by
  have hco : Gauges.copyOrientation I (Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w)) =
      Gauges.transverse (Gauges.orientation w) :=
    Recipes.Integrator.LinkCoding.MomentEstimates.copyOrientation_wallCopy I w _
  have hpt : Closure.Improvement.phasedNominalPoint I
      (Closure.Improvement.phasedReference I w a z ω) ω =
      toPlane (Gauges.displacement I (Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w)) ω) +
        toPlane (⌈(z.2 : ℝ) + Gauges.phaseFraction I a -
          (Gauges.meshPoint I w (toPlane (Gauges.displacement I
            (Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w)) ω))).2 - 1/2⌉ •
          I.periods (Gauges.transverse (Gauges.orientation w))) := by
    simp only [Closure.Improvement.phasedNominalPoint, Closure.Improvement.phasedReference, hco,
      R418.toPlane_add]
  rw [hpt, meshPoint_add_period]
  simp only [Pi.single_eq_same, mul_one]
  rw [abs_le]
  constructor <;> linarith [Int.le_ceil ((z.2 : ℝ) + Gauges.phaseFraction I a -
      (Gauges.meshPoint I w (toPlane (Gauges.displacement I
        (Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w)) ω))).2 - 1/2),
    Int.ceil_lt_add_one ((z.2 : ℝ) + Gauges.phaseFraction I a -
      (Gauges.meshPoint I w (toPlane (Gauges.displacement I
        (Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w)) ω))).2 - 1/2)]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts
