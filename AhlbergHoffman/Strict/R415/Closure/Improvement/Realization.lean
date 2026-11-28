/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Primary
public import AhlbergHoffman.Strict.R415.Recipes.Links
public import AhlbergHoffman.Strict.R415.Closure.Improvement.PhasedGauge
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Costs
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Transitions

/-! # The primary construction on the shared road realization

New definitions, no theorem.

**Why these definitions exist.** The existing `Recipes/Primary` builds its walls, baselines and
environments in `Primary/Worlds.lean` (world `(primary, 0)` for both directions, its own wall
copies, phase shifts, retained bands and seeds), but evaluates gauges of the labels
`(w, Primary.wallCopy …, k, 0)`, whose anchors lie on `Gauges.road`, a different road; and
`Fields.X = Links.X` lives on `Links.wall`. The gauge must be that of the SAME road whose
costs it corrects (the gauge `g_i` at the `i`th marked cut of a road, with `L_i = X_i/β + E_i`
on the same walls).
Here every road is the integrator's shared realization: keys `Gauges.worldKey`, walls
`Links.wall`, centers `Links.center`, environments `Gauges.environment`, roads `Gauges.road`,
label gauges `Gauges.gauge`, and the slot link `Links.X`. No existing definition is edited.

**Gauge.** Every gauge and link below is the row-equivariant one of
`PhasedGauge.lean` (`phasedGauge`, `phasedMarkedGauge`, `phasedInterpolatedGauge`,
`phasedInfimum`, `phasedX`): registration at the phased nominal point and references moving with
their meshes, so that row
translations permute the per-mesh gauges and the row laws are exactly equal.

Existing definitions reused unchanged (they do not depend on the realization):
`Recipes.Primary.slope`, `cutRadius`, `heightRadius`, `meetPair`, `primaryRow`, `phaseStep`,
`sNumerator`, `geometry`; `correctedOccurrenceCost`, `incomingRow`, `outgoingRow`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Improvement

open Integrator Recipes Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Keys and copies -/

/-- The primary world of direction `o`. -/
def primaryKey (o : Fin 2) : WorldKey := Gauges.worldKey WorldKind.primary o 0

/-- The completion generating the common primary baseline. -/
def baselineKey (o : Fin 2) : WorldKey := Gauges.worldKey WorldKind.primaryBaseline o 0

/-- The completion generating the common spare baseline. -/
def spareKey (o : Fin 2) : WorldKey := Gauges.worldKey WorldKind.spareBaseline o 0

/-- A separate comparison completion for the spare gauge, with a fresh exterior.
Its retained band equals the generator's, but its private weights are independent
of the inputs generating the spare road. -/
def spareComparisonKey (o : Fin 2) : WorldKey := Gauges.worldKey WorldKind.spare o 0

/-- The first absolute wall column before a transition chain: `i` for `Γ_i^-`, `i - 63` for
`Γ_i^+`. -/
def transitionStart (side : Fin 2) (i : ℤ) : ℤ := if side = 0 then i else i - 63

/-- The joint world of the transition `(side, i)`: the integrator's per-slot completion with
start `i • period`. -/
def transitionKey (I : Run P p S) (o side : Fin 2) (i : ℤ) : WorldKey :=
  Gauges.transitionWorld I o side i

/-- The physical copy of the common primary baseline: the improved family, origin `0`. -/
def baselineCopy (I : Run P p S) (o : Fin 2) : RoadCopy I.periods I.plan.phaseSize :=
  ((baselineKey o, ⟨0, I.plan.phaseSize.pos⟩, RoadKind.primary),
    if o = 0 then .inl (QuotientAddGroup.mk (0 : ℤ × ℤ))
    else .inr (QuotientAddGroup.mk (0 : ℤ × ℤ)))

/-- The nominal origin of the spare baseline: the transverse offset `10 s` along the walls. -/
def spareOrigin (I : Run P p S) (o : Fin 2) : ℤ × ℤ :=
  (10 * Recipes.Primary.sNumerator I) • Recipes.Primary.phaseStep I o

/-- The physical copy of the common spare baseline. -/
def spareCopy (I : Run P p S) (o : Fin 2) : RoadCopy I.periods I.plan.phaseSize :=
  ((spareKey o, ⟨0, I.plan.phaseSize.pos⟩, RoadKind.spare),
    if o = 0 then .inl (QuotientAddGroup.mk (spareOrigin I o))
    else .inr (QuotientAddGroup.mk (spareOrigin I o)))

/-! ### Roads and environments -/

/-- The common primary baseline, generated once in its own completion. -/
def baselineRoad (I : Run P p S) (o : Fin 2) (ω : I.Ω) : ParametrizedWalk :=
  Gauges.road I (baselineKey o) (baselineCopy I o) ω

/-- The common spare baseline, generated once in its own completion. -/
def spareRoad (I : Run P p S) (o : Fin 2) (ω : I.Ω) : ParametrizedWalk :=
  Gauges.road I (spareKey o) (spareCopy I o) ω

/-- Wall `j` of the primary world. -/
def primaryWall (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) : ParametrizedWalk :=
  Links.wall I (primaryKey o) j ω

/-- The absolute wall `j` of the transition world `(o, side, i)`. -/
def transitionWall (I : Run P p S) (o side : Fin 2) (i j : ℤ) (ω : I.Ω) : ParametrizedWalk :=
  Links.wall I (transitionKey I o side i) j ω

/-- The environment of the primary world (actual weights on `T_p`). -/
def primaryEnvironment (I : Run P p S) (o : Fin 2) (ω : I.Ω) : Config :=
  Gauges.environment I (primaryKey o) ω

/-- The environment of a transition world (actual weights on `T_t`). -/
def transitionEnvironment (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω) : Config :=
  Gauges.environment I (transitionKey I o side i) ω

/-- The spare comparison environment, with an exterior independent of the road's
generating completion. -/
def spareEnvironment (I : Run P p S) (o : Fin 2) (ω : I.Ω) : Config :=
  Gauges.environment I (spareComparisonKey o) ω

/-- The height offset `θ_j` of wall `j` of world `w`, relative to the world start, in the
`(v, B)` coordinates. -/
def wallHeight (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω) : ℝ :=
  (Links.coordinates I w (toPlane (Gauges.displacement I (Gauges.wallCopy I w j) ω))).2

/-! ### Meetings, cuts, rows and centers -/

/-- The canonical meeting of a road `R` with wall `j` of world `w`: road clock within `8r` of
`t₀`, wall clock within `(1+s)8r` of the start-relative height `h₀` minus the wall's height
offset. -/
def wallMeeting (I : Run P p S) (w : WorldKey) (R : ParametrizedWalk) (t₀ h₀ : ℝ) (j : ℤ)
    (ω : I.Ω) : ℤ × ℤ :=
  Recipes.Primary.meetPair R (Links.wall I w j ω)
    (t₀ - Recipes.Primary.cutRadius I) (t₀ + Recipes.Primary.cutRadius I)
    (h₀ - wallHeight I w j ω - Recipes.Primary.heightRadius I)
    (h₀ - wallHeight I w j ω + Recipes.Primary.heightRadius I)

/-- The primary cut `c_i`: occurrence indices on the primary baseline and on primary wall `i`
of their canonical common vertex. -/
def cutPair (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℤ × ℤ :=
  wallMeeting I (primaryKey o) (baselineRoad I o ω) i (i * Recipes.Primary.slope I) i ω

/-- The center occurrence of primary wall `j` at the start-relative height `y`. -/
def primaryCenter (I : Run P p S) (o : Fin 2) (j : ℤ) (y : ℝ) (ω : I.Ω) : ℝ :=
  Links.center I (primaryKey o) j y ω

/-- The absolute row of the transition `(side, i)` at the absolute wall `j`
(improvement:transitions:eq1–eq2). -/
def transitionRowAbs (I : Run P p S) (side : Fin 2) (i j : ℤ) : ℝ :=
  if side = 0 then incomingRow (Recipes.Primary.slope I) i j
  else outgoingRow (Recipes.Primary.slope I) (i - 63) j

/-- The same row measured from the transition world's start (height `i s`), as used by
`Links.center` and the link band. -/
def transitionRow (I : Run P p S) (side : Fin 2) (i j : ℤ) : ℝ :=
  transitionRowAbs I side i j - i * Recipes.Primary.slope I

/-- The center occurrence of the absolute wall `j` of the transition world at height `y`. -/
def transitionCenter (I : Run P p S) (o side : Fin 2) (i j : ℤ) (y : ℝ) (ω : I.Ω) : ℝ :=
  Links.center I (transitionKey I o side i) j y ω

/-- Meeting of the primary (`lift = 0`) or spare (`lift = 10 s`) baseline with the absolute wall
`j` of the transition world `(o, side, i)`. -/
def transitionMeeting (I : Run P p S) (o side : Fin 2) (i : ℤ) (R : ParametrizedWalk)
    (lift : ℝ) (j : ℤ) (ω : I.Ω) : ℤ × ℤ :=
  wallMeeting I (transitionKey I o side i) R (j : ℝ)
    (((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift) j ω

/-- The spare marked-cut occurrence coordinate of nominal parameter `k`. -/
def spareCut (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) : ℝ :=
  cutParameter (spareRoad I o ω) (k : ℝ)

/-- The canonical cut of slot `i` is an actual window meeting (the tracking event). -/
def CutHit (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : Prop :=
  ∃ a b, P1.windowMeeting ((i : ℝ) - Recipes.Primary.cutRadius I)
    ((i : ℝ) + Recipes.Primary.cutRadius I)
    ((i : ℝ) * Recipes.Primary.slope I - wallHeight I (primaryKey o) i ω -
      Recipes.Primary.heightRadius I)
    ((i : ℝ) * Recipes.Primary.slope I - wallHeight I (primaryKey o) i ω +
      Recipes.Primary.heightRadius I)
    (baselineRoad I o ω, primaryWall I o i ω) a b

/-! ### The gauge-dependent fields -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The wall gauge `g_i` of the primary world at the cut `c_i`: the interpolated gauge
of primary wall `i` at the cut occurrence, shared by the two
neighboring slots. -/
def cutGauge (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  phasedInterpolatedGauge hPF hp hMoment hμ I (primaryKey o) i ω ((cutPair I o i ω).2 : ℝ)

/-- The spare gauge H_s in the fresh comparison world. Its labeled road is the
preserved spare road; its completion is distinct from that road's private
completion.
The generating-world gauge is not used. -/
def spareGauge (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) : ℝ :=
  phasedGauge hPF hp hMoment hμ I (spareComparisonKey o, spareCopy I o, k, 0) ω

/-- Raw signed cost of the primary baseline from `c_i` to `c_{i+1}`, in the primary world. -/
def baselineCost (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  P2.rawOccurrenceCost I.f.h (primaryEnvironment I o ω) (baselineRoad I o ω)
    ((cutPair I o i ω).1 : ℝ) ((cutPair I o (i + 1) ω).1 : ℝ)

/-- `B_i`: the normalized corrected cost of the baseline subpath from `c_i` to `c_{i+1}` in the
endpoint convention `g_i, g_{i+1}`. -/
def baseline (I : Run P p S) : Fin 2 → ℤ → I.Ω → ℝ := fun o i ω =>
  (baselineCost I o i ω - cutGauge hPF hp hMoment hμ I o (i + 1) ω +
    cutGauge hPF hp hMoment hμ I o i ω) / I.β

/-- The two corrected residual wall movements of slot `i`: wall `i` from `c_i` to the left
center, wall `i+1` from the right center to `c_{i+1}`. -/
def residualArms (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  correctedOccurrenceCost I.f.h (primaryEnvironment I o ω) (primaryWall I o i ω)
      (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) i ω) ((cutPair I o i ω).2 : ℝ)
      (primaryCenter I o i (Recipes.Primary.primaryRow I i) ω) +
    correctedOccurrenceCost I.f.h (primaryEnvironment I o ω) (primaryWall I o (i + 1) ω)
      (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) (i + 1) ω)
      (primaryCenter I o (i + 1) (Recipes.Primary.primaryRow I i) ω)
      ((cutPair I o (i + 1) ω).2 : ℝ)

/-- `E_i`: the normalized residual wall arms of slot `i` (improvement:primary:eq1). -/
def error (I : Run P p S) : Fin 2 → ℤ → I.Ω → ℝ :=
  fun o i ω => residualArms hPF hp hMoment hμ I o i ω / I.β

/-- `Z_i = min(B_i, X_i/β + E_i)` with the integrator's slot link `X_i`.
With `2 ≤ plan.links` the slot link is that of the primary world of direction `o`
(`phased_X_primaryLink`). -/
def primaryMinimum (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  min (baseline hPF hp hMoment hμ I o i ω)
    (phasedX hPF hp hMoment hμ I (Links.primaryLink I o) i ω / I.β +
      error hPF hp hMoment hμ I o i ω)

/-! ### Forward transitions -/

/-- The center-corrected link value between the absolute walls `j, j+1` of the transition world
`(o, side, i)` at its row (links:definition; the integrator's infimum). -/
def transitionLink (I : Run P p S) (o side : Fin 2) (i j : ℤ) (ω : I.Ω) : ℝ :=
  (phasedInfimum hPF hp hMoment hμ I (transitionKey I o side i) j
    (transitionRow I side i j) ω).toReal

/-- The interpolated gauge of the absolute wall `j` of the transition world at its center of
start-relative height `y`. -/
def transitionCenterGauge (I : Run P p S) (o side : Fin 2) (i j : ℤ) (y : ℝ) (ω : I.Ω) : ℝ :=
  phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o side i) j ω
    (transitionCenter I o side i j y ω)

/-- The 62 center-corrected links from wall `k + 1` to wall `k + 63`, `k = transitionStart`,
and the 61 corrected center-to-center movements on the intervening walls. -/
def chainInterior (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  (∑ t : Fin 62, transitionLink hPF hp hMoment hμ I o side i
      (transitionStart side i + 1 + (t : ℕ)) ω) +
    ∑ t : Fin 61, correctedOccurrenceCost I.f.h (transitionEnvironment I o side i ω)
      (transitionWall I o side i (transitionStart side i + 2 + (t : ℕ)) ω)
      (phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o side i)
        (transitionStart side i + 2 + (t : ℕ)) ω)
      (transitionCenter I o side i (transitionStart side i + 2 + (t : ℕ))
        (transitionRow I side i (transitionStart side i + 1 + (t : ℕ))) ω)
      (transitionCenter I o side i (transitionStart side i + 2 + (t : ℕ))
        (transitionRow I side i (transitionStart side i + 2 + (t : ℕ))) ω)

/-- The corrected seams of a chain at its first and last walls `k + 1`, `k + 63`: from the
meeting occurrence `first` to the first center, and from the last center to `last`. -/
def chainEnds (I : Run P p S) (o side : Fin 2) (i : ℤ) (first last : ℤ) (ω : I.Ω) : ℝ :=
  P2.rawOccurrenceCost I.f.h (transitionEnvironment I o side i ω)
      (transitionWall I o side i (transitionStart side i + 1) ω) (first : ℝ)
      (transitionCenter I o side i (transitionStart side i + 1)
        (transitionRow I side i (transitionStart side i + 1)) ω) -
    transitionCenterGauge hPF hp hMoment hμ I o side i (transitionStart side i + 1)
      (transitionRow I side i (transitionStart side i + 1)) ω +
    transitionCenterGauge hPF hp hMoment hμ I o side i (transitionStart side i + 63)
      (transitionRow I side i (transitionStart side i + 62)) ω +
    P2.rawOccurrenceCost I.f.h (transitionEnvironment I o side i ω)
      (transitionWall I o side i (transitionStart side i + 63) ω)
      (transitionCenter I o side i (transitionStart side i + 63)
        (transitionRow I side i (transitionStart side i + 62)) ω) (last : ℝ)

/-- Raw cost of the incoming transition `Γ_i^-` with its seams: primary baseline from `c_i` to
wall `i+1`, the chain at rows (improvement:transitions:eq1), wall `i+63` to the spare baseline,
spare baseline to its marked cut `i + 64`. -/
def incomingRaw (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 0 i ω) (baselineRoad I o ω)
      ((cutPair I o i ω).1 : ℝ)
      ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).1 : ℝ) +
    chainEnds hPF hp hMoment hμ I o 0 i
      (transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).2
      (transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63) ω).2 ω +
    chainInterior hPF hp hMoment hμ I o 0 i ω +
    P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 0 i ω) (spareRoad I o ω)
      ((transitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63) ω).1 :
        ℝ)
      (spareCut I o (i + 64) ω)

/-- Raw cost of the outgoing transition `Γ_i^+` with its seams, from the spare marked cut
`i - 63` through walls `i - 62, …, i` to `c_{i+1}` (improvement:transitions:eq2). -/
def outgoingRaw (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 1 i ω) (spareRoad I o ω)
      (spareCut I o (i - 63) ω)
      ((transitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62) ω).1 :
        ℝ) +
    chainEnds hPF hp hMoment hμ I o 1 i
      (transitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62) ω).2
      (transitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).2 ω +
    chainInterior hPF hp hMoment hμ I o 1 i ω +
    P2.rawOccurrenceCost I.f.h (transitionEnvironment I o 1 i ω) (baselineRoad I o ω)
      ((transitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).1 : ℝ)
      ((cutPair I o (i + 1) ω).1 : ℝ)

/-- `C_i^-` (side 0: start gauge `g_i`, end gauge `H_s` at spare cut `i + 64`) and `C_i^+`
(side 1: start gauge `H_s` at spare cut `i - 63`, end gauge `g_{i+1}`), normalized by `β`. -/
def transition (I : Run P p S) : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ := fun o side i ω =>
  if side = 0 then
    (incomingRaw hPF hp hMoment hμ I o i ω - spareGauge hPF hp hMoment hμ I o (i + 64) ω +
      cutGauge hPF hp hMoment hμ I o i ω) / I.β
  else
    (outgoingRaw hPF hp hMoment hμ I o i ω - cutGauge hPF hp hMoment hμ I o (i + 1) ω +
      spareGauge hPF hp hMoment hμ I o (i - 63) ω) / I.β

/-- The signed normalized corrected spare period from marked cut `i` to `i+1`, using `H_s`, in
the fresh spare comparison completion (improvement:transitions:eq4: `V_i` is its absolute value).
This is the `spare` input of the charge recipe. -/
def spare (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  P2.correctedPeriod I.f.h (spareEnvironment I o ω) (spareRoad I o ω)
    (fun k => spareGauge hPF hp hMoment hμ I o k ω) i / I.β

/-! ### Period and switch costs used by the gauge estimates -/

/-- The primary-world gauges of the common baseline at its marked cuts (its extra label in the
primary world). -/
def baselineGauges (I : Run P p S) (o : Fin 2) (ω : I.Ω) : ℤ → ℝ :=
  fun k => phasedGauge hPF hp hMoment hμ I (primaryKey o, baselineCopy I o, k, 0) ω

/-- The corrected periods of the common baseline in the primary world (found:eq-slope). -/
def baselinePeriodCost (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) : ℝ :=
  P2.correctedPeriod I.f.h (primaryEnvironment I o ω) (baselineRoad I o ω)
    (baselineGauges hPF hp hMoment hμ I o ω) k

/-- The label switch at the cut `c_i`: the baseline's primary-world interpolated gauge minus the
wall gauge `g_i` at the common vertex (found:lem-envelope, switches at intersections). -/
def switchCost (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  P2.interpolatedGauge I.f.h (primaryEnvironment I o ω) (baselineRoad I o ω)
      (baselineGauges hPF hp hMoment hμ I o ω) ((cutPair I o i ω).1 : ℝ) -
    cutGauge hPF hp hMoment hμ I o i ω

/-- The corrected periods of primary wall `j` (found:eq-slope). -/
def wallPeriodCost (I : Run P p S) (o : Fin 2) (j k : ℤ) (ω : I.Ω) : ℝ :=
  P2.correctedPeriod I.f.h (primaryEnvironment I o ω) (primaryWall I o j ω)
    (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) j ω) k

/-- The normalized corrected cost of the physical crossing of slot `i`, `L_i = X_i/β + E_i`. -/
def crossing (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  phasedX hPF hp hMoment hμ I (Links.primaryLink I o) i ω / I.β +
    error hPF hp hMoment hμ I o i ω

/-- Everything in `C_i^± β` except the 62 link values: forward baseline portions, interpolated
wall movements and all gauge seams. -/
def transitionRest (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  transition hPF hp hMoment hμ I o side i ω * I.β -
    ∑ t : Fin 62, transitionLink hPF hp hMoment hμ I o side i
      (transitionStart side i + 1 + (t : ℕ)) ω

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Improvement
