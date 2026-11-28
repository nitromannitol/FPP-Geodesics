/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors.ExteriorWindows
public import AhlbergHoffman.Strict.R415.Closure.Defs.Corridors
import Mathlib.Tactic

/-! # The clock-distance exterior lies outside the test windows

The clock-distance exterior of a test road is the floor (entry) or ceiling (exit) of the cut
parameter at the clock `u = face − origin ∓ 100(8H+21)`. Here `face` is the site coordinate moved by
`box + margin + 2` outside the type's box, and `origin` is the road's mesh coordinate along its
family. The clock at the floor of a cut is at most `u`, and at the ceiling at least `u`
(`clock_floor_cutParameter_le`, `le_clock_ceil_cutParameter`). The center level of the entry
(exit) cell is `cell + z + 1/2 − origin` in the same coordinate, so the origin cancels. The entry
and exit cells lie in the box, so `u` is beyond the windows by more than `margin + 100(8H+21)`.
No sample property is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- **The clock-distance exterior windows** of a test type whose cells lie in its box, with a
window at most `margin + 100(8H+21) + 1`, at every sample. -/
theorem clockExterior_windows_of (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (z : Site) (ω : I.Ω)
    (hin1 : |(ty.inCell.1 : ℝ)| ≤ ty.box) (hin2 : |(ty.inCell.2 : ℝ)| ≤ ty.box)
    (hout1 : |(ty.outCell.1 : ℝ)| ≤ ty.box) (hout2 : |(ty.outCell.2 : ℝ)| ≤ ty.box)
    (hw : (ty.window : ℝ) ≤ D.margin + 100 * (8 * I.plan.H + 21) + 1) :
    (RealizedAccess.road I o (shiftLabel ty.incoming z) ω).1.2
        (RealizedAccess.clockExterior D I o ty z false ω) <
      RealizedAccess.centerLevel I o (shiftLabel ty.incoming z) (ty.inCell + siteVec z) ω -
        (ty.window : ℝ) ∧
    RealizedAccess.centerLevel I o (shiftLabel ty.outgoing z) (ty.outCell + siteVec z) ω +
        (ty.window : ℝ) <
      (RealizedAccess.road I o (shiftLabel ty.outgoing z) ω).1.2
        (RealizedAccess.clockExterior D I o ty z true ω) := by
  have hb : (0 : ℝ) ≤ ty.box := Nat.cast_nonneg _
  have hD : (0 : ℝ) ≤ D.margin := Nat.cast_nonneg _
  have hH : (0 : ℝ) ≤ I.plan.H := Nat.cast_nonneg _
  have hin1' := (abs_le.1 hin1).1
  have hin2' := (abs_le.1 hin2).1
  have hout1' := (abs_le.1 hout1).2
  have hout2' := (abs_le.1 hout2).2
  constructor
  · unfold RealizedAccess.clockExterior
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (clock_floor_cutParameter_le _ _).trans_lt ?_
    unfold RealizedAccess.centerLevel
    split_ifs with hf
    · simp only [Prod.fst_add, Int.cast_add]
      push_cast
      linarith
    · simp only [Prod.snd_add, Int.cast_add]
      push_cast
      linarith
  · unfold RealizedAccess.clockExterior
    simp only [↓reduceIte]
    refine lt_of_lt_of_le ?_ (le_clock_ceil_cutParameter _ _)
    unfold RealizedAccess.centerLevel
    split_ifs with hf
    · simp only [Prod.fst_add, Int.cast_add]
      push_cast
      linarith
    · simp only [Prod.snd_add, Int.cast_add]
      push_cast
      linarith

theorem abs_testInt_le (Q : ℕ) (j : Fin (2 * Q + 1)) : |(Closure.testInt Q j : ℝ)| ≤ Q := by
  have hj := j.isLt
  unfold Closure.testInt
  push_cast
  rw [abs_le]
  have : ((j : ℕ) : ℝ) ≤ 2 * Q := by exact_mod_cast Nat.le_of_lt_succ hj
  constructor <;> linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))]

/-- **The clock-distance exterior windows of the source design**, at every sample. -/
theorem clockExterior_windows_source (I : Run P p S) (o : Fin 2) (m : ℕ)
    (t : Fin (Closure.sourceDesign p I.plan.g o I.plan.H m).τ) (z : Site) (ω : I.Ω) :
    (RealizedAccess.road I o
        (shiftLabel ((Closure.sourceDesign p I.plan.g o I.plan.H m).type t).incoming z) ω).1.2
        (RealizedAccess.clockExterior (Closure.sourceDesign p I.plan.g o I.plan.H m) I o
          ((Closure.sourceDesign p I.plan.g o I.plan.H m).type t) z false ω) <
      RealizedAccess.centerLevel I o
          (shiftLabel ((Closure.sourceDesign p I.plan.g o I.plan.H m).type t).incoming z)
          (((Closure.sourceDesign p I.plan.g o I.plan.H m).type t).inCell + siteVec z) ω -
        (((Closure.sourceDesign p I.plan.g o I.plan.H m).type t).window : ℝ) ∧
    RealizedAccess.centerLevel I o
          (shiftLabel ((Closure.sourceDesign p I.plan.g o I.plan.H m).type t).outgoing z)
          (((Closure.sourceDesign p I.plan.g o I.plan.H m).type t).outCell + siteVec z) ω +
        (((Closure.sourceDesign p I.plan.g o I.plan.H m).type t).window : ℝ) <
      (RealizedAccess.road I o
        (shiftLabel ((Closure.sourceDesign p I.plan.g o I.plan.H m).type t).outgoing z) ω).1.2
        (RealizedAccess.clockExterior (Closure.sourceDesign p I.plan.g o I.plan.H m) I o
          ((Closure.sourceDesign p I.plan.g o I.plan.H m).type t) z true ω) := by
  have hbox : ∀ (Q : ℕ) (j : Fin (2 * Q + 1)), |(Closure.testInt Q j : ℝ)| ≤ ((4 * Q + 100 : ℕ) : ℝ) :=
    fun Q j => (abs_testInt_le Q j).trans (by push_cast; linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)])
  refine clockExterior_windows_of _ I o _ z ω ?_ ?_ ?_ ?_ ?_
  · exact hbox _ _
  · exact hbox _ _
  · exact hbox _ _
  · exact hbox _ _
  · change ((2 : ℕ) : ℝ) ≤ ((100 * (8 * I.plan.H + 21) : ℕ) : ℝ) + 100 * (8 * I.plan.H + 21) + 1
    push_cast
    have : (0 : ℝ) ≤ I.plan.H := Nat.cast_nonneg _
    linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2
