/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Realization

/-! # Tube-localized costs and fields

New definitions, no theorem.

**Why new definitions.** `AdmissibleRoad.tracking` holds only almost
surely, while `AdmissibleRoad.locality` makes only the window RECORDS functions of the tube
inputs. A cost read along a road (`P2.rawOccurrenceCost`, `P2.interpolatedGauge`,
`P2.correctedPeriod`, `walkCost`) reads the environment at every edge of the record, and on a null
set those edges can leave any bounded region (a road with a long excursion on a null set is still
admissible). So `Measurable[World.observation T]` statements about the current fields
and the exact locality of the output tube are false. Roads that track everywhere
would give exactly local fields. Here every cost reads the environment of its world
only on a deterministic box of edges around the slot, link or transition (`maskedEnvironment`).
On the almost-sure event where the roads track, every edge read lies in its box, so the localized
costs equal the current ones (`ae_local_eq`). By construction they are exactly local.
This is the device of the existing local comparisons (a tracking hypothesis,
`LocalComparison.comparisonTracking`), realized as a deterministic mask.

**Meetings.** Every meeting used here is `localMeetPair`: the canonical meeting of its
window, or the occurrences at the window centres when the window has no common vertex. The
canonical meetings exist almost surely, where the two agree with `cutPair` and
`transitionMeeting`; the fallback keeps every road portion read near its slot on every sample.

Boxes are in the `(v, B)` coordinates `Links.coordinates` of the world (relative to its
start). Walls are `a₀ = 1 − s²` apart horizontally. Every box exceeds the bands of the pieces it
contains (`s/50` link band, `s/20` drawdown, `r = s/1000` tracking, marked wall periods of length
one) by at least one unit. The crossing paths of `Links.Crossing` are confined to their band and
strip, which lie inside `linkBox`, so the path costs are unchanged EVERYWHERE.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Improvement

open Integrator Recipes Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Boxes and the masked environment -/

/-- The edges with both endpoints in the closed box `[x₀, x₁] × [y₀, y₁]` of the `(v, B)`
coordinates of world `w`. -/
def coordBox (I : Run P p S) (w : WorldKey) (x₀ x₁ y₀ y₁ : ℝ) : Set Edge :=
  {e | ∀ x y : ℤ × ℤ, e.1 = s(x, y) →
    (Links.coordinates I w (toPlane x)).1 ∈ Icc x₀ x₁ ∧
      (Links.coordinates I w (toPlane x)).2 ∈ Icc y₀ y₁ ∧
      (Links.coordinates I w (toPlane y)).1 ∈ Icc x₀ x₁ ∧
      (Links.coordinates I w (toPlane y)).2 ∈ Icc y₀ y₁}

/-- The environment of world `w` read only on the edges of `T` (zero elsewhere). -/
def maskedEnvironment (I : Run P p S) (w : WorldKey) (T : Set Edge) (ω : I.Ω) : Config :=
  fun e => if e ∈ T then Gauges.environment I w ω e else 0

/-- The horizontal wall spacing `a₀ = 1 − s²`. -/
def wallSpacing (I : Run P p S) : ℝ := 1 - (I.plan.g.s : ℝ) ^ 2

/-- The box of the link between walls `j, j+1` of world `w` at row `row`: three wall spacings
beyond its strip, height within `3` of its row. -/
def linkBox (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) : Set Edge :=
  coordBox I w ((Links.columnCoordinate I w j - 3) * wallSpacing I)
    ((Links.columnCoordinate I w j + 4) * wallSpacing I) (row - 3) (row + 3)

/-- The box of primary slot `i` of world `w`: walls `i, i+1`, the cuts,
the baseline between them and the link, with every marked wall period they meet. -/
def slotBox (I : Run P p S) (w : WorldKey) (i : ℤ) : Set Edge :=
  coordBox I w ((Links.columnCoordinate I w i - 3) * wallSpacing I)
    ((Links.columnCoordinate I w i + 4) * wallSpacing I)
    (Links.columnCoordinate I w i * (I.plan.g.s : ℝ) - 3)
    (Links.columnCoordinate I w i * (I.plan.g.s : ℝ) + 4)

/-- The box of the cut `c_i` on wall `i` of world `w`. -/
def cutBox (I : Run P p S) (w : WorldKey) (i : ℤ) : Set Edge :=
  coordBox I w ((Links.columnCoordinate I w i - 3) * wallSpacing I)
    ((Links.columnCoordinate I w i + 3) * wallSpacing I)
    (Links.columnCoordinate I w i * (I.plan.g.s : ℝ) - 3)
    (Links.columnCoordinate I w i * (I.plan.g.s : ℝ) + 3)

/-- The box of the transition `(o, side, i)` in its joint world: relative columns `[−70, 70]`,
heights `|y| ≤ 80 s + 3` (64 walls, rows within `10 s` of the slope). -/
def transitionBox (I : Run P p S) (o side : Fin 2) (i : ℤ) : Set Edge :=
  coordBox I (transitionKey I o side i) (-70 * wallSpacing I) (70 * wallSpacing I)
    (-(80 * (I.plan.g.s : ℝ)) - 3) (80 * (I.plan.g.s : ℝ) + 3)

/-- The box of the spare period `k` in the spare completion. -/
def spareBox (I : Run P p S) (o : Fin 2) (k : ℤ) : Set Edge :=
  coordBox I (spareKey o) (((k : ℝ) - 3) * wallSpacing I) (((k : ℝ) + 4) * wallSpacing I)
    ((k : ℝ) * (I.plan.g.s : ℝ) + 10 * (I.plan.g.s : ℝ) - 3)
    ((k : ℝ) * (I.plan.g.s : ℝ) + 10 * (I.plan.g.s : ℝ) + 4)

/-! ### Meetings with local fallbacks -/

/-- The canonical meeting of the window `[a, b] × [c, d]` of `R` and `W`, or, when the window has
no common vertex, the LOCAL fallback `(⌈cutParameter R ((a + b) / 2)⌉, ⌈cutParameter W ((c + d) / 2)⌉)`
(the occurrences at the two window centres): `Recipes.Primary.meetPair` with its global default
`(0, 0)` replaced. Occurrence `0` of the primary baseline or the spare road sits at column `0`,
far from the slot, so the global default made the localized costs and routes read those roads from
their origins on the (null) meeting-failure events.
`Deterministic.Slots.primaryCutOccurrence` falls back the same way. -/
def localMeetPair (R W : ParametrizedWalk) (a b c d : ℝ) : ℤ × ℤ :=
  if h : ∃ i j, P1.windowMeeting a b c d (R, W) i j then
    P1.canonicalWindowPair a b c d ⟨(R, W), h⟩
  else (⌈cutParameter R ((a + b) / 2)⌉, ⌈cutParameter W ((c + d) / 2)⌉)

/-- `Closure.Improvement.wallMeeting` with the local fallback. -/
def localWallMeeting (I : Run P p S) (w : WorldKey) (R : ParametrizedWalk) (t₀ h₀ : ℝ) (j : ℤ)
    (ω : I.Ω) : ℤ × ℤ :=
  localMeetPair R (Links.wall I w j ω)
    (t₀ - Recipes.Primary.cutRadius I) (t₀ + Recipes.Primary.cutRadius I)
    (h₀ - wallHeight I w j ω - Recipes.Primary.heightRadius I)
    (h₀ - wallHeight I w j ω + Recipes.Primary.heightRadius I)

/-- The primary cut `c_i` with the local fallback (`Closure.Improvement.cutPair` on `CutHit`). -/
def localCutPair (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℤ × ℤ :=
  localWallMeeting I (primaryKey o) (baselineRoad I o ω) i (i * Recipes.Primary.slope I) i ω

/-- The meeting of a baseline with the absolute wall `j` of the transition world `(o, side, i)`,
with the local fallback (`Closure.Improvement.transitionMeeting` on the meeting event). -/
def localTransitionMeeting (I : Run P p S) (o side : Fin 2) (i : ℤ) (R : ParametrizedWalk)
    (lift : ℝ) (j : ℤ) (ω : I.Ω) : ℤ × ℤ :=
  localWallMeeting I (transitionKey I o side i) R (j : ℝ)
    (((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift) j ω

/-- The level `i s − θ_i` of the cut of slot `i` on its wall: the centre of the height window of
`localCutPair`. -/
def cutWallLevel (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  (i : ℝ) * Recipes.Primary.slope I - wallHeight I (primaryKey o) i ω

/-- The cut window of slot `i` has a meeting: the condition of `localMeetPair` in `localCutPair`. -/
def CutMeets (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : Prop :=
  ∃ a b, P1.windowMeeting ((i : ℝ) - Recipes.Primary.cutRadius I)
    ((i : ℝ) + Recipes.Primary.cutRadius I)
    (cutWallLevel I o i ω - Recipes.Primary.heightRadius I)
    (cutWallLevel I o i ω + Recipes.Primary.heightRadius I)
    (baselineRoad I o ω, Links.wall I (primaryKey o) i ω) a b

/-- **The evaluation point of the localized cut gauge**:
the canonical wall occurrence of the cut when its window has a meeting, and otherwise the real
parameter `cutParameter W (i s − θ_i)`, whose clock is exactly the window centre. The integer
fallback occurrence `⌈cutParameter W (i s − θ_i)⌉` of `localCutPair` has a clock bounded below only:
off the tracking event a gauge evaluated there read wall data outside the wall's input window
`[−3, 3]` (`Output.WallInputsAgree`). The path pieces keep the integer occurrence, since forward
portions read positions only. -/
def localCutPoint (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  if CutMeets I o i ω then ((localCutPair I o i ω).2 : ℝ)
  else cutParameter (Links.wall I (primaryKey o) i ω) (cutWallLevel I o i ω)

/-- On the meeting event the evaluation point is the cut's wall occurrence. -/
theorem localCutPoint_of_meets {I : Run P p S} {o : Fin 2} {i : ℤ} {ω : I.Ω}
    (h : CutMeets I o i ω) : localCutPoint I o i ω = ((localCutPair I o i ω).2 : ℝ) := by
  unfold localCutPoint
  rw [ite_eq_left h]

/-- `CutHit` is the meeting event of the cut window. -/
theorem localCutPoint_of_cutHit {I : Run P p S} {o : Fin 2} {i : ℤ} {ω : I.Ω}
    (h : CutHit I o i ω) : localCutPoint I o i ω = ((localCutPair I o i ω).2 : ℝ) :=
  localCutPoint_of_meets h

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-! ### The localized link family -/

/-- The phased interpolated gauge of wall `j` of world `w`, its raw costs read on `T`. -/
def localInterpolatedGauge (I : Run P p S) (w : WorldKey) (j : ℤ) (T : Set Edge) (ω : I.Ω)
    (u : ℝ) : ℝ :=
  P2.interpolatedGauge I.f.h (maskedEnvironment I w T ω) (Links.wall I w j ω)
    (phasedMarkedGauge hPF hp hMoment hμ I w j ω) u

/-- The center-adjusted crossing cost with every environment read on the link's
box: `phasedCost` localized. -/
def localCost (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c : Links.Crossing I w j row ω) : ℝ :=
  P2.rawOccurrenceCost I.f.h (maskedEnvironment I w (linkBox I w j row) ω) (Links.wall I w j ω)
      (Links.center I w j row ω) c.leftOccurrence +
    ((metricGraphWalkCost (maskedEnvironment I w (linkBox I w j row) ω) c.path : ℝ) -
      I.f.h (walkPoint (Links.wall I w (j + 1) ω) c.rightOccurrence -
        walkPoint (Links.wall I w j ω) c.leftOccurrence)) +
    P2.rawOccurrenceCost I.f.h (maskedEnvironment I w (linkBox I w j row) ω)
      (Links.wall I w (j + 1) ω) c.rightOccurrence (Links.center I w (j + 1) row ω) +
    localInterpolatedGauge hPF hp hMoment hμ I w j (linkBox I w j row) ω (Links.center I w j row ω) -
    localInterpolatedGauge hPF hp hMoment hμ I w (j + 1) (linkBox I w j row) ω
      (Links.center I w (j + 1) row ω)

/-- The localized infimum over the crossing class. -/
def localInfimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) : EReal :=
  ⨅ c : Links.Crossing I w j row ω, (localCost hPF hp hMoment hμ I w j row ω c : EReal)

/-- The localized full row field at row spacing `1/m`. -/
def localRowValue (I : Run P p S) (w : WorldKey) (j k : ℤ) (ω : I.Ω) : ℝ :=
  (localInfimum hPF hp hMoment hμ I w j ((k : ℝ) / (I.plan.phaseSize : ℝ)) ω).toReal

/-- **The localized slot link** (the record's `X`): `phasedX` with the link box. -/
def localX (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (i : ℤ) (ω : I.Ω) : ℝ :=
  (localInfimum hPF hp hMoment hμ I
    (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) i
    (((i : ℝ) + 1/2) * (I.plan.g.s : ℝ)) ω).toReal

/-- The localized normalized row family (the extraction rows). -/
def localRecipeRows (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (j : ℕ) (k : ℤ) : I.Ω → ℝ :=
  fun ω => localRowValue hPF hp hMoment hμ I
    (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) j k ω / I.β

/-! ### The localized primary slot -/

/-- The wall gauge `g_i` at the cut (at `localCutPoint`), its raw costs read on the cut box. -/
def localCutGauge (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  localInterpolatedGauge hPF hp hMoment hμ I (primaryKey o) i (cutBox I (primaryKey o) i) ω
    (localCutPoint I o i ω)

/-- The baseline cost from `c_i` to `c_{i+1}`, read on the slot box. -/
def localBaselineCost (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  P2.rawOccurrenceCost I.f.h (maskedEnvironment I (primaryKey o) (slotBox I (primaryKey o) i) ω)
    (baselineRoad I o ω) ((localCutPair I o i ω).1 : ℝ) ((localCutPair I o (i + 1) ω).1 : ℝ)

/-- **Localized `B_i`**. -/
def localBaseline (I : Run P p S) : Fin 2 → ℤ → I.Ω → ℝ := fun o i ω =>
  (localBaselineCost I o i ω - localCutGauge hPF hp hMoment hμ I o (i + 1) ω +
    localCutGauge hPF hp hMoment hμ I o i ω) / I.β

/-- The two residual wall movements of slot `i`, read on the slot box,
from and to the cut evaluation points `localCutPoint`. -/
def localResidualArms (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  correctedOccurrenceCost I.f.h (maskedEnvironment I (primaryKey o) (slotBox I (primaryKey o) i) ω)
      (primaryWall I o i ω) (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) i ω)
      (localCutPoint I o i ω) (primaryCenter I o i (Recipes.Primary.primaryRow I i) ω) +
    correctedOccurrenceCost I.f.h
      (maskedEnvironment I (primaryKey o) (slotBox I (primaryKey o) i) ω)
      (primaryWall I o (i + 1) ω) (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) (i + 1) ω)
      (primaryCenter I o (i + 1) (Recipes.Primary.primaryRow I i) ω)
      (localCutPoint I o (i + 1) ω)

/-- **Localized `E_i`** (improvement:primary:eq1). -/
def localError (I : Run P p S) : Fin 2 → ℤ → I.Ω → ℝ :=
  fun o i ω => localResidualArms hPF hp hMoment hμ I o i ω / I.β

/-- **Localized `Z_i = min(B_i, X_i/β + E_i)`**. -/
def localPrimaryMinimum (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  min (localBaseline hPF hp hMoment hμ I o i ω)
    (localX hPF hp hMoment hμ I (Links.primaryLink I o) i ω / I.β +
      localError hPF hp hMoment hμ I o i ω)

/-! ### The localized transitions -/

/-- The localized center-corrected link of the transition world `(o, side, i)` between the
absolute walls `j, j+1` at its row. -/
def localTransitionLink (I : Run P p S) (o side : Fin 2) (i j : ℤ) (ω : I.Ω) : ℝ :=
  (localInfimum hPF hp hMoment hμ I (transitionKey I o side i) j
    (transitionRow I side i j) ω).toReal

/-- The masked environment of the transition `(o, side, i)`. -/
def transitionEnv (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω) : Config :=
  maskedEnvironment I (transitionKey I o side i) (transitionBox I o side i) ω

/-- The 62 localized links and the 61 localized center-to-center wall movements. -/
def localChainInterior (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  (∑ t : Fin 62, localTransitionLink hPF hp hMoment hμ I o side i
      (transitionStart side i + 1 + (t : ℕ)) ω) +
    ∑ t : Fin 61, correctedOccurrenceCost I.f.h (transitionEnv I o side i ω)
      (transitionWall I o side i (transitionStart side i + 2 + (t : ℕ)) ω)
      (phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o side i)
        (transitionStart side i + 2 + (t : ℕ)) ω)
      (transitionCenter I o side i (transitionStart side i + 2 + (t : ℕ))
        (transitionRow I side i (transitionStart side i + 1 + (t : ℕ))) ω)
      (transitionCenter I o side i (transitionStart side i + 2 + (t : ℕ))
        (transitionRow I side i (transitionStart side i + 2 + (t : ℕ))) ω)

/-- The localized seams of the chain at its first and last walls. -/
def localChainEnds (I : Run P p S) (o side : Fin 2) (i : ℤ) (first last : ℤ) (ω : I.Ω) : ℝ :=
  P2.rawOccurrenceCost I.f.h (transitionEnv I o side i ω)
      (transitionWall I o side i (transitionStart side i + 1) ω) (first : ℝ)
      (transitionCenter I o side i (transitionStart side i + 1)
        (transitionRow I side i (transitionStart side i + 1)) ω) -
    localInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o side i) (transitionStart side i + 1)
      (transitionBox I o side i) ω
      (transitionCenter I o side i (transitionStart side i + 1)
        (transitionRow I side i (transitionStart side i + 1)) ω) +
    localInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o side i)
      (transitionStart side i + 63) (transitionBox I o side i) ω
      (transitionCenter I o side i (transitionStart side i + 63)
        (transitionRow I side i (transitionStart side i + 62)) ω) +
    P2.rawOccurrenceCost I.f.h (transitionEnv I o side i ω)
      (transitionWall I o side i (transitionStart side i + 63) ω)
      (transitionCenter I o side i (transitionStart side i + 63)
        (transitionRow I side i (transitionStart side i + 62)) ω) (last : ℝ)

/-- The localized raw cost of `Γ_i^-` with its seams. -/
def localIncomingRaw (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  P2.rawOccurrenceCost I.f.h (transitionEnv I o 0 i ω) (baselineRoad I o ω)
      ((localCutPair I o i ω).1 : ℝ)
      ((localTransitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).1 : ℝ) +
    localChainEnds hPF hp hMoment hμ I o 0 i
      (localTransitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).2
      (localTransitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63) ω).2 ω +
    localChainInterior hPF hp hMoment hμ I o 0 i ω +
    P2.rawOccurrenceCost I.f.h (transitionEnv I o 0 i ω) (spareRoad I o ω)
      ((localTransitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63) ω).1 :
        ℝ)
      (spareCut I o (i + 64) ω)

/-- The localized raw cost of `Γ_i^+` with its seams. -/
def localOutgoingRaw (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  P2.rawOccurrenceCost I.f.h (transitionEnv I o 1 i ω) (spareRoad I o ω)
      (spareCut I o (i - 63) ω)
      ((localTransitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62) ω).1 :
        ℝ) +
    localChainEnds hPF hp hMoment hμ I o 1 i
      (localTransitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62) ω).2
      (localTransitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).2 ω +
    localChainInterior hPF hp hMoment hμ I o 1 i ω +
    P2.rawOccurrenceCost I.f.h (transitionEnv I o 1 i ω) (baselineRoad I o ω)
      ((localTransitionMeeting I o 1 i (baselineRoad I o ω) 0 i ω).1 : ℝ)
      ((localCutPair I o (i + 1) ω).1 : ℝ)

/-- **Localized `C_i^±`**. -/
def localTransition (I : Run P p S) : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ := fun o side i ω =>
  if side = 0 then
    (localIncomingRaw hPF hp hMoment hμ I o i ω - spareGauge hPF hp hMoment hμ I o (i + 64) ω +
      localCutGauge hPF hp hMoment hμ I o i ω) / I.β
  else
    (localOutgoingRaw hPF hp hMoment hμ I o i ω - localCutGauge hPF hp hMoment hμ I o (i + 1) ω +
      spareGauge hPF hp hMoment hμ I o (i - 63) ω) / I.β

/-- **Localized signed spare period** (improvement:transitions:eq4), read on the spare box. -/
def localSpare (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  P2.correctedPeriod I.f.h (maskedEnvironment I (spareKey o) (spareBox I o i) ω) (spareRoad I o ω)
    (fun k => spareGauge hPF hp hMoment hμ I o k ω) i / I.β

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Improvement
