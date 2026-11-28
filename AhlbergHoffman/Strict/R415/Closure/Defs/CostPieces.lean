/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.LocalCarrier
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Integrability

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Improvement
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}

/-- Edges contributing to a signed road-interval cost, with fractional endpoint
edges and multiplicity forgotten. -/
def intervalEdges (R : ParametrizedWalk) (u v : ℝ) : Set Edge :=
  {e | ∃ k : ℤ, min u v < (k : ℝ)+1 ∧ (k : ℝ) < max u v ∧
    e.1 = s(R.1.1 k,R.1.1 (k+1))}

/-- All interval-cost edges in a fixed nominal window. These are geometric
envelopes for the costs below, including marked-period interpolation. -/
def windowEdges (R : ParametrizedWalk) (a b : ℝ) : Set Edge :=
  intervalEdges R (cutParameter R a) (cutParameter R b)

/-- Edges used by a lattice candidate in the primary tie comparison. -/
def candidateEdges {x y : ℤ × ℤ} (γ : grid.Walk x y) : Set Edge :=
  {e | ∃ k : Fin γ.length, e.1 = s(γ.getVert k.val,γ.getVert (k.val+1))}

/-- Edges with nonzero fractional cost in a metric-graph crossing. -/
def crossingEdges : {x y : MetricGraphPoint} → MetricGraphWalk x y → Set Edge
  | _,_,.nil _ => ∅
  | _,_,.cons step tail =>
      (if step.startFraction = step.endFraction then ∅ else
        {⟨s(step.startVertex,step.endVertex),step.adjacent⟩}) ∪ crossingEdges tail

/-- Piece types in the actual localized costs; this is only an index set,
with no hypotheses or analytic fields. -/
inductive CostPiece where
  | link (w : WorldKey) (j : ℤ) (row : ℝ)
  | slot (o : Fin 2) (i : ℤ)
  | cut (o : Fin 2) (i : ℤ)
  | transition (o side : Fin 2) (i : ℤ)
  | spare (o : Fin 2) (i : ℤ)

/-- The actual box used to mask the cost of each piece type. -/
def costPieceBox (I : Run P p S) : CostPiece → Set Edge
  | .link w j row => linkBox I w j row
  | .slot o i => slotBox I (primaryKey o) i
  | .cut o i => cutBox I (primaryKey o) i
  | .transition o side i => transitionBox I o side i
  | .spare o i => spareBox I o i

/-- The same link wall windows and all of its eligible crossing paths.
Every arm and every marked-period interpolation in localCost is covered. -/
def linkCostEdges (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) : Set Edge :=
  (⋃ b : Fin 2, windowEdges (Links.wall I w (j+b.val) ω)
    (row-2-wallHeight I w (j+b.val) ω) (row+2-wallHeight I w (j+b.val) ω)) ∪
  {e | ∃ c : Links.Crossing I w j row ω, e ∈ crossingEdges c.path}

/-- A primary slot's raw-cost windows and BOTH tie-rule candidate walks,
for both the current and localized selectors. -/
def slotCostEdges {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
    (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : Set Edge :=
  windowEdges (baselineRoad I o ω) ((i : ℝ)-1) ((i : ℝ)+2) ∪
  (⋃ b : Fin 2, windowEdges (primaryWall I o (i+b.val) ω)
    ((i : ℝ)*Recipes.Primary.slope I-2-wallHeight I (primaryKey o) (i+b.val) ω)
    ((i : ℝ)*Recipes.Primary.slope I+3-wallHeight I (primaryKey o) (i+b.val) ω)) ∪
  candidateEdges (Output.baselinePiece I o i ω) ∪
  candidateEdges (Output.crossingPiece hPF hp hMoment hμ I o i ω) ∪
  candidateEdges (Output.localCrossingPiece hPF hp hMoment hμ I o i ω)

/-- Transition windows include both preserved baselines, all 63 chain walls,
the 62 link classes, both end attachments and marked-period interpolation.
The source world starts at i periods, so its box uses relative columns. -/
def transitionCostEdges (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω) : Set Edge :=
  windowEdges (baselineRoad I o ω) ((i : ℝ)-66) ((i : ℝ)+66) ∪
  windowEdges (spareRoad I o ω) ((i : ℝ)-66) ((i : ℝ)+66) ∪
  (⋃ t : Fin 63,
    let j := transitionStart side i+1+t.val
    windowEdges (transitionWall I o side i j ω)
      (-80*(I.plan.g.s : ℝ)-2-wallHeight I (transitionKey I o side i) j ω)
      (80*(I.plan.g.s : ℝ)+2-wallHeight I (transitionKey I o side i) j ω)) ∪
  (⋃ t : Fin 62,
    let j := transitionStart side i+1+t.val
    linkCostEdges I (transitionKey I o side i) j (transitionRow I side i j) ω)

/-- The read-edge envelopes for every masked cost. No support of a raw cost
on a null exceptional input is asserted here. -/
def costPieceEdges {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
    (I : Run P p S) (ω : I.Ω) : CostPiece → Set Edge
  | .link w j row => linkCostEdges I w j row ω
  | .slot o i => slotCostEdges hPF hp hMoment hμ I o i ω
  | .cut o i => windowEdges (primaryWall I o i ω)
      ((i : ℝ)*Recipes.Primary.slope I-2-wallHeight I (primaryKey o) i ω)
      ((i : ℝ)*Recipes.Primary.slope I+2-wallHeight I (primaryKey o) i ω)
  | .transition o side i => transitionCostEdges I o side i ω
  | .spare o i => windowEdges (spareRoad I o ω) (i : ℝ) ((i : ℝ)+1)

/-- The simultaneous tracking event for the actual completed-world roads. -/
def allRoadsTrack (I : Run P p S) (ω : I.Ω) : Prop :=
  ∀ (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize) (u : ℝ),
    ‖I.plan.g.frame ((1/(I.n : ℝ)) •
      (walkPoint (Gauges.road I w c ω) u-toPlane (Gauges.displacement I c ω)) -
      (Gauges.road I w c ω).1.2 u • Recipes.Integrator.copyDirection I c)‖ ≤
      (I.plan.g.s : ℝ)/1000

end AhlbergHoffman.Strict.R415.Closure
