/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Constraints
import AhlbergHoffman.Strict.R415.Recipes.Primary.Measurable
import AhlbergHoffman.Strict.R415.Recipes.Integrator.Measurability

/-! # Countable finite routes with compact fraction variables

The code is
countable; the fractions are optimized over a compact space separately
for each code. This includes fractional internal subdivisions of edges.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

/-- Wall occurrence indices and a finite ordered family of oriented edges. -/
abbrev Code := ℤ × ℤ × (Σ n : ℕ, Fin n → OrientedEdge)

/-- One fixed code order, independent of the world sample and run. -/
instance codeEncodable : Encodable Code := Encodable.ofCountable Code

/-- Both wall fractions and both fractions of every physical edge traversal. -/
abbrev Fractions (q : Code) := unitInterval × unitInterval × (Fin q.2.2.1 → unitInterval × unitInterval)

def steps (q : Code) (t : Fractions q) : List StepDescription :=
  List.ofFn fun i => (q.2.2.2 i, t.2.2 i)

def leftOccurrence (q : Code) (t : Fractions q) : ℝ := (q.1 : ℝ) + t.1

def rightOccurrence (q : Code) (t : Fractions q) : ℝ := (q.2.1 : ℝ) + t.2.1

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}

open AhlbergHoffman.Strict.R415.Integrator

/-- Literal finite data entering the closed constraints. -/
def state (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (q : Code) (t : Fractions q) : RouteState q.2.2.1 :=
  (((Links.wall I w j ω).1.2 (leftOccurrence q t) -
      (Links.wall I w j ω).1.2 (Links.center I w j row ω),
    (Links.wall I w (j + 1) ω).1.2 (rightOccurrence q t) -
      (Links.wall I w (j + 1) ω).1.2 (Links.center I w (j + 1) row ω)),
    (walkPoint (Links.wall I w j ω) (leftOccurrence q t),
      walkPoint (Links.wall I w (j + 1) ω) (rightOccurrence q t)),
    fun i => ((StepDescription.start (q.2.2.2 i, t.2.2 i)).val,
      (StepDescription.finish (q.2.2.2 i, t.2.2 i)).val))

theorem stateSegments_state (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (q : Code) (t : Fractions q) :
    stateSegments (state I w j row ω q t) =
      (steps q t).map (fun s => (s.start.val, s.finish.val)) := by
  rw [steps, List.map_ofFn]
  rfl

theorem continuous_walkPoint (R : ParametrizedWalk) : Continuous (walkPoint R) := by
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    Roads.continuous_interpolateSequence (fun k => toPlane (R.1.1 k) i))

theorem continuous_state (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) (q : Code) :
    Continuous (state I w j row ω q) := by
  have hl : Continuous (leftOccurrence q) := by unfold leftOccurrence; fun_prop
  have hr : Continuous (rightOccurrence q) := by unfold rightOccurrence; fun_prop
  have hcL := ((Links.wall I w j ω).1.2.continuous.comp hl).sub
    (continuous_const (y := (Links.wall I w j ω).1.2 (Links.center I w j row ω)))
  have hcR := ((Links.wall I w (j + 1) ω).1.2.continuous.comp hr).sub
    (continuous_const (y := (Links.wall I w (j + 1) ω).1.2 (Links.center I w (j + 1) row ω)))
  have hx := (continuous_walkPoint (Links.wall I w j ω)).comp hl
  have hy := (continuous_walkPoint (Links.wall I w (j + 1) ω)).comp hr
  have hs : Continuous (fun t : Fractions q => fun i =>
      ((StepDescription.start (q.2.2.2 i, t.2.2 i)).val,
        (StepDescription.finish (q.2.2.2 i, t.2.2 i)).val)) := by
    apply continuous_pi
    intro i
    unfold StepDescription.start StepDescription.finish edgePoint
    fun_prop
  exact (hcL.prodMk hcR).prodMk ((hx.prodMk hy).prodMk hs)

/-- One continuous constraint function for a fixed physical route code. -/
def constraint (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (q : Code)
    (ω : I.Ω) : C(Fractions q, ℝ) :=
  ⟨fun t => closedSetTest {d : RouteState q.2.2.1 | AdmissibleState I w j row d}
      (state I w j row ω q t),
    (continuous_closedSetTest _).comp (continuous_state I w j row ω q)⟩

theorem constraint_eq_zero_iff (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (q : Code) (t : Fractions q) :
    constraint I w j row q ω t = 0 ↔ AdmissibleState I w j row (state I w j row ω q t) :=
  closedSetTest_eq_zero_iff _ (isClosed_admissibleState I w j row _) _

theorem measurable_center (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    Measurable (Links.center I w j row) := by
  have hR := measurable_road I w (Gauges.wallCopy I w j)
  have hd : Measurable (fun ω : I.Ω => Gauges.displacement I (Gauges.wallCopy I w j) ω) := by
    unfold Gauges.displacement
    exact (measurable_of_countable (fun a => Gauges.nominalOrigin I (Gauges.wallCopy I w j) +
      Gauges.offsetVector I (I.periods (Gauges.copyOrientation I (Gauges.wallCopy I w j))) a)).comp
        (Gauges.measurable_phase I _)
  have hc : Measurable (fun ω : I.Ω =>
      row - (Links.coordinates I w (toPlane (Gauges.displacement I (Gauges.wallCopy I w j) ω))).2) :=
    measurable_const.sub ((measurable_of_countable
      (fun z : ℤ × ℤ => (Links.coordinates I w (toPlane z)).2)).comp hd)
  exact P1.measurable_cutParameter.comp (hR.prodMk hc)

theorem measurable_state (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (q : Code) (t : Fractions q) :
    Measurable (fun ω => state I w j row ω q t) := by
  have hL := measurable_road I w (Gauges.wallCopy I w j)
  have hR := measurable_road I w (Gauges.wallCopy I w (j + 1))
  have hcL := (Primary.measurable_clock hL (measurable_const (a := leftOccurrence q t))).sub
    (Primary.measurable_clock hL (measurable_center I w j row))
  have hcR := (Primary.measurable_clock hR (measurable_const (a := rightOccurrence q t))).sub
    (Primary.measurable_clock hR (measurable_center I w (j + 1) row))
  have hx := P1.measurable_walkPoint.comp (hL.prodMk (measurable_const (a := leftOccurrence q t)))
  have hy := P1.measurable_walkPoint.comp (hR.prodMk (measurable_const (a := rightOccurrence q t)))
  exact (hcL.prodMk hcR).prodMk ((hx.prodMk hy).prodMk measurable_const)

theorem measurable_constraint (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (q : Code) (t : Fractions q) :
    Measurable (fun ω => constraint I w j row q ω t) :=
  (continuous_closedSetTest _).measurable.comp (measurable_state I w j row q t)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
