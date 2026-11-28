/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Links
public import AhlbergHoffman.Strict.R415.Geometry.Targets

/-! # The two orientations of extraction

A template of orientation zero
uses endpoint a and the (A,B) frame; orientation one uses endpoint b and
its coordinate transpose. Its target and column count are its own.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.R415.Integrator

open Recipes

variable {μ : PlaneNorm} {f : FlatFace μ}

def orientedFrame (g : RoadGeometry f) (o : Fin 2) : Plane ≃L[ℝ] (Fin 2 → ℝ) :=
  if o = 0 then abFrame g else (abFrame g).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin 2 => ℝ) (Equiv.swap 0 1))

theorem orientedFrame_zero (g : RoadGeometry f) (o : Fin 2) (x : Plane) :
    orientedFrame g o x 0 = abFrame g x o := by fin_cases o <;> rfl

theorem orientedFrame_one (g : RoadGeometry f) (o : Fin 2) (x : Plane) :
    orientedFrame g o x 1 = abFrame g x (Gauges.transverse o) := by fin_cases o <;> rfl

variable {P : Measure Config} [MeasureTheory.IsProbabilityMeasure P] {p : ℝ}
  {S : Schedule μ}

end AhlbergHoffman.Strict.R415.Integrator
