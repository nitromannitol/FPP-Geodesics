/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side

/-! # The common gauge with the phased conditioning window

The radius, center and lag agree with the phased gauge.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Improvement
open Integrator Recipes
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F] {S : Schedule μ}
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The fixed lag `L₀ = 4R′`, `R′ = phasedRadius I = 8(H+3)+20`, between the marked anchor `y` and the anchor `x`.
Any integer `L₀ > R + 2H + 2 + 2J` would do, and `4R` exceeds this bound for
every registration distance `J ≤ 11H + 29`. -/
def commonLag (I : Run P p S) : ℕ := 4 * phasedRadius I

/-- The coordinates of a preserved baseline's common inputs `(η₀, ξ)`: the actual weights on its
own retained tube, its own completion's exterior weights, and its own seed copies.
Phases are absent: a baseline has the deterministic longitudinal phase zero. -/
def commonCoordinates (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize) :
    Set I.Coord := fun q =>
  match q with
  | .inl (none, e) => e ∈ Gauges.retained I w
  | .inl (some w', e) => w' = w ∧ e ∉ Gauges.retained I w
  | .inr (.inl (r, _)) => r.1 = c.1
  | .inr (.inr _) => False

/-- The forward baseline cost `Q_{y,x}` from the marked anchor `L₀` periods before the marked cut
`k` to the cut `k`, computed in the baseline's own completion (the same function of `(η₀, ξ)`
in every world). -/
def commonSpan (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ)
    (ω : I.Ω) : ℝ :=
  P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
    (cutParameter (Gauges.road I w c ω) ((k - (commonLag I : ℤ) : ℤ) : ℝ))
    (cutParameter (Gauges.road I w c ω) (k : ℝ))

/-- The reference COMPARISON world for a preserved generator. In particular it
is never the generator itself. -/
def commonMeanWorld (w : WorldKey) : WorldKey :=
  if w.1 = WorldKind.spareBaseline then spareComparisonKey (Gauges.orientation w)
  else primaryKey (Gauges.orientation w)

/-- **The common-input gauge** `g^in_x = m_x + E[Q_{y,x} | F^in_x] − E Q_{y,x}` at the marked cut
`k` of the baseline copy `c` generated in its own completion `w`, with the explicit product kernel
onto the common coordinates of the cells of the SAME `Q_R′(x)` as `phasedGauge` in each offset
mesh, averaged over the offsets.
`m_x` is the label mean in a COMPARISON world with an independent exterior.
It is not the mean in the generating completion.
It enters only through the bound `commonGauge_bound`, not through a field recipe. -/
def commonGauge (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ)
    (ω : I.Ω) : ℝ :=
  (∫ ω', Gauges.potential hPF hp hMoment hμ I (commonMeanWorld w, c, k, 0) ω' ∂I.Q F) +
    (∑ a : Fin (I.plan.phaseSize : ℕ),
      Recipes.Access.signedKernel (I.Q F)
        {q | q ∈ commonCoordinates I w c ∧
          Gauges.cell I w a q ∈ Fields.square (phasedRadius I)
            (phasedRegistration I a (w, c, k, 0) ω)}
        (commonSpan I w c k) ω) / (I.plan.phaseSize : ℝ) -
    ∫ ω', commonSpan I w c k ω' ∂I.Q F

/-- The common-input gauge interpolated along the common baseline with its own raw cost. -/
def commonInterpolated (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
    (ω : I.Ω) (u : ℝ) : ℝ :=
  P2.interpolatedGauge I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
    (fun k => commonGauge hPF hp hMoment hμ I w c k ω) u

/-- The preserved primary or spare copy, indexed by `b = 0` or `b = 1`. -/
def preservedCopy (I : Run P p S) (o b : Fin 2) : RoadCopy I.periods I.plan.phaseSize :=
  if b = 0 then baselineCopy I o else spareCopy I o

/-- The completion generating that same preserved copy. -/
def preservedWorld (o b : Fin 2) : WorldKey :=
  if b = 0 then baselineKey o else spareKey o

/-- The reference comparison world of primary (b=0) or spare (b=1). -/
def comparisonWorld (o b : Fin 2) : WorldKey :=
  if b = 0 then primaryKey o else spareComparisonKey o

/-- The mean used by `commonGauge` is exactly the corresponding comparison-world
mean. This holds by definition. -/
theorem commonMeanWorld_preserved (o b : Fin 2) :
    commonMeanWorld (preservedWorld o b) = comparisonWorld o b := by
  fin_cases o <;> fin_cases b <;> rfl

/-- Edgewise swap of the two comparison environments. It acts on the whole
completed environments, fixes the retained common band, leaves the generating
private completion untouched, and fixes every seed and phase coordinate. -/
def comparisonSwap (I : Run P p S) (w₀ w : WorldKey) (ω : I.Ω) : I.Ω :=
  fun q => match q with
  | .inl (key, e) => ω (.inl (Equiv.swap
      (if e ∈ Gauges.retained I w₀ then none else some w₀)
      (if e ∈ Gauges.retained I w then none else some w) key, e))
  | .inr r => ω (.inr r)

/-- Spatial coordinates in the conditioning square; phases are kept separately.
The preserved copies have phase zero, so this deterministic registration equals
`phasedRegistration` at every sample. -/
def commonSpatialWindow (I : Run P p S) (w : WorldKey)
    (c : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ))
    (k : ℤ) : Set I.Coord :=
  {q | Gauges.cell I w a q ∈ Fields.square (phasedRadius I)
    (Gauges.registration I a (w, c, k, 0))} \ Fields.phaseCoordinates (I := I)

/-- The earlier anchor `y`, `4R′` periods before `x`. -/
def commonRouteStart (I : Run P p S) (w : WorldKey) (o b : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) : ℤ × ℤ :=
  Gauges.registration I a (w, preservedCopy I o b, k - (commonLag I : ℤ), 0)

/-- The reference index `x + (4R′,4R′)` of the SAME phased gauge. -/
def commonRouteEnd (I : Run P p S) (w : WorldKey) (o b : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) : ℤ × ℤ :=
  Gauges.registration I a (w, preservedCopy I o b, k, 0) +
    (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))

/-- An A-road in orientation zero, a B-road in orientation one, at the offset
mesh height `y + a/m`. It is an additional comparison copy in its own world's
completion, with longitudinal phase zero. -/
def upperComparisonCopy (I : Run P p S) (w : WorldKey)
    (a : Fin (I.plan.phaseSize : ℕ)) (y : ℤ) : RoadCopy I.periods I.plan.phaseSize :=
  ((w, a, RoadKind.comparison), if Gauges.orientation w = 0 then
    .inl ((y • I.periods 1 : ℤ × ℤ) : RoadPosition (I.periods 0)) else
    .inr ((y • I.periods 0 : ℤ × ℤ) : RoadPosition (I.periods 1)))

/-- Mesh vertices of the route: attach to the left wall, climb it, attach to the
upper comparison road, follow it, attach to the reference wall. The upper row
is `4R′` above the conditioning center. -/
def commonRouteVertex (I : Run P p S) (w : WorldKey) (o b : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) (j : Fin 6) : ℤ × ℤ :=
  let t := commonRouteStart I w o b a k
  let q := commonRouteEnd I w o b a k
  match j.val with
  | 0 | 1 => t
  | 2 | 3 => (t.1, q.2)
  | _ => q

/-- Actual labels along the exterior route, including the non-neighbour wall
cuts and upper-road cuts. No neighbour premise is imposed. -/
def commonRouteLabel (I : Run P p S) (w : WorldKey) (o b : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) (j : Fin 6) (ω : I.Ω) : I.Λ :=
  let q := commonRouteEnd I w o b a k
  let v := commonRouteVertex I w o b a k j
  match j.val with
  | 0 => (w, preservedCopy I o b, k - (commonLag I : ℤ), 0)
  | 3 | 4 => (w, upperComparisonCopy I w a q.2,
      v.1 + Gauges.absoluteStartColumn I w, 0)
  | _ => phasedReference I w a v ω

/-- The padded rectangle for one of the five signed trips; phases are parameters.
These are supports of LOCAL representatives, not of unmodified raw road costs. -/
def commonRouteSupport (I : Run P p S) (w : WorldKey) (o b : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) (j : Fin 5) : Set I.Coord :=
  let u := commonRouteVertex I w o b a k ⟨j.val, by omega⟩
  let v := commonRouteVertex I w o b a k ⟨j.val + 1, by omega⟩
  {i | let z := Gauges.cell I w a i
       min u.1 v.1 - (I.plan.H + 3 : ℕ) ≤ z.1 ∧
       z.1 ≤ max u.1 v.1 + (I.plan.H + 3 : ℕ) ∧
       min u.2 v.2 - (I.plan.H + 3 : ℕ) ≤ z.2 ∧
       z.2 ≤ max u.2 v.2 + (I.plan.H + 3 : ℕ)} \ Fields.phaseCoordinates (I := I)

end AhlbergHoffman.Strict.R415.Closure.Improvement
