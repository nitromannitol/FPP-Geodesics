/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Context

@[expose] public noncomputable section
open MeasureTheory
open scoped Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- Re-pair actual and private coordinates across a retained-band edge.
The pair is exchanged exactly when translation changes membership of the
retained edge set; other private worlds retain their key. -/
def completedWeightKey (T : Set Edge) (w : WorldKey) (z : ℤ × ℤ) (e : Edge)
    (k : Option WorldKey) : Option WorldKey :=
  if (e ∈ T ↔ Bridge.edgeShift z e ∈ T) then k
  else if k = none then some w else if k = some w then none else k

/-- Translate the completed environment as one configuration. Actual and
private weights are re-paired by `completedWeightKey`; seeds use the
existing copy and private-input shift. This map claims no simultaneous
translation of the other completed worlds. -/
def completedLatticeShift (I : Run P p S) (w : WorldKey) (z : ℤ × ℤ)
    (ω : I.Ω) : I.Ω := fun i =>
  match i with
  | .inl (k,e) => ω (.inl (completedWeightKey (Gauges.retained I w) w z e k,
      Bridge.edgeShift z e))
  | .inr q => latticeShift I Output.KeyShift.fixed z ω (.inr q)

/-- The integer access translation in one completed world,
with the same longitudinal phase-key correction as the coarse map. -/
def completedCoarseShift (I : Run P p S) (w : WorldKey) (d : Access.Site) : I.Ω → I.Ω :=
  phaseSiteShift I (fun v => -wallLongitudinalDisplacement I d v) ∘
    completedLatticeShift I w (siteDisplacement I d)

end AhlbergHoffman.Strict.R415.Closure
