/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Context

/-! # Access in each template's actual environment and wall family -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.RealizedAccess
open Integrator Recipes Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The actual primary world of this template. -/
def world (o : Fin 2) : WorldKey := Gauges.worldKey WorldKind.primary o 0

/-- Integer sites in the template's ordered axes. -/
def relativeSite (o : Fin 2) (d : Site) : Site :=
  Access.siteOfInt fun i => siteCoord d (if i = 0 then o else Gauges.transverse o)

/-- Canonical walls and transverse comparison roads in the SAME template world.
 Relative family one
is the canonical wall, with exactly the copy used by Links.wall. -/
def copy (I : Run P p S) (o : Fin 2) (l : RoadLabel) : RoadCopy I.periods I.plan.phaseSize :=
  if l.family = 1 then Gauges.wallCopy I (world o) l.index
  else ((world o, ⟨0, I.plan.phaseSize.pos⟩, RoadKind.comparison),
    if o = 0 then .inl ((l.index • I.periods 1) : RoadPosition (I.periods 0))
    else .inr ((l.index • I.periods 0) : RoadPosition (I.periods 1)))

/-- An input road in the extraction world. -/
def road (I : Run P p S) (o : Fin 2) (l : RoadLabel) : I.Ω → ParametrizedWalk :=
  Gauges.road I (world o) (copy I o l)

/-- Its marked gauge label, retaining that physical copy and comparison world. -/
def label (I : Run P p S) (o : Fin 2) (l : RoadLabel) (k : ℤ) : I.Λ :=
  (world o, copy I o l, k, 0)

/-- The own-parameter level of the cell's longitudinal center. -/
def centerLevel (I : Run P p S) (o : Fin 2) (l : RoadLabel) (c : ℤ × ℤ) (ω : I.Ω) : ℝ :=
  let x := Gauges.meshPoint I (world o) (toPlane (Gauges.displacement I (copy I o l) ω))
  if l.family = 0 then (c.1 : ℝ) + 1/2 - x.1 else (c.2 : ℝ) + 1/2 - x.2

/-- The same first-occurrence center used in costs and gauges. -/
def center (I : Run P p S) (o : Fin 2) (l : RoadLabel) (c : ℤ × ℤ) (ω : I.Ω) : ℝ :=
  cutParameter (road I o l ω) (centerLevel I o l c ω)

/-- The template's own completed environment. -/
def environment (I : Run P p S) (o : Fin 2) : I.Ω → Config := Gauges.environment I (world o)

/-- The cell assignment, with the template's orientation. -/
def cell (I : Run P p S) (o : Fin 2) : I.Coord → ℤ × ℤ :=
  Gauges.cell I (world o) ⟨0, I.plan.phaseSize.pos⟩

/-- The polygon in the template's (A,B) coordinates, with rational relative
h-levels. -/
def polygon (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site) : Set Plane :=
  {x | let ξ := sourceFrame I o ((1 / (I.n : ℝ)) • x)
       let u := ξ 0 - (siteVec z).1
       let v := ξ 1 - (siteVec z).2
       |u| ≤ ty.box ∧ |v| ≤ ty.box ∧
       (ty.slabLow : ℝ) ≤ u * I.f.h (Output.outputDirection I.plan.g o) +
         v * I.f.h (Output.outputDirection I.plan.g (Gauges.transverse o)) ∧
       u * I.f.h (Output.outputDirection I.plan.g o) +
         v * I.f.h (Output.outputDirection I.plan.g (Gauges.transverse o)) ≤ (ty.slabHigh : ℝ)}

/-- The declared own-parameter window. -/
def InWindow (I : Run P p S) (o : Fin 2) (L : ℕ) (l : RoadLabel)
    (c : ℤ × ℤ) (ω : I.Ω) (u : ℝ) : Prop :=
  (road I o l ω).1.2 u ∈ Icc (centerLevel I o l c ω - L) (centerLevel I o l c ω + L)

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The final per-offset product-kernel gauge on the ACTUAL marked labels. -/
def markedGauge (I : Run P p S) (o : Fin 2) (l : RoadLabel) (ω : I.Ω) (k : ℤ) : ℝ :=
  Improvement.phasedGauge hPF hp hMoment hμ I (label I o l k) ω

/-- Interpolation on this physical road and this environment. -/
def gauge (I : Run P p S) (o : Fin 2) (l : RoadLabel) (ω : I.Ω) (u : ℝ) : ℝ :=
  P2.interpolatedGauge I.f.h (environment I o ω) (road I o l ω)
    (markedGauge hPF hp hMoment hμ I o l ω) u

/-- The admissible physical test class, with fractional attachments and all
segment points in the closed polygon. -/
def TestPath (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site) (ω : I.Ω) : Type :=
  let lm := shiftLabel ty.incoming z
  let lp := shiftLabel ty.outgoing z
  let am := centerLevel I o lm (ty.inCell + siteVec z) ω
  let ap := centerLevel I o lp (ty.outCell + siteVec z) ω
  TunnelPath (road I o lm ω) (road I o lp ω)
    (am - ty.window) (am + ty.window) (ap - ty.window) (ap + ty.window) (polygon I o ty z)

/-- The extended center-adjusted physical infimum, before division by beta. -/
def infimum (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site) (ω : I.Ω) : EReal :=
  let lm := shiftLabel ty.incoming z
  let lp := shiftLabel ty.outgoing z
  let cm := center I o lm (ty.inCell + siteVec z) ω
  let cp := center I o lp (ty.outCell + siteVec z) ω
  let am := centerLevel I o lm (ty.inCell + siteVec z) ω
  let ap := centerLevel I o lp (ty.outCell + siteVec z) ω
  tunnelInfimum I.f.h (environment I o ω) (road I o lm ω) (road I o lp ω)
    (gauge hPF hp hMoment hμ I o lm ω cm) (gauge hPF hp hMoment hμ I o lp ω cp) cm cp
    (am - ty.window) (am + ty.window) (ap - ty.window) (ap + ty.window) (polygon I o ty z)

/-- The internal improvement (over the test paths in the polygon), zero for an empty class by the
convention for the extended infimum. -/
def improvement (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site) (ω : I.Ω) : ℝ :=
  -(infimum hPF hp hMoment hμ I o ty z ω).toReal / I.β

end AhlbergHoffman.Strict.R415.Closure.RealizedAccess
