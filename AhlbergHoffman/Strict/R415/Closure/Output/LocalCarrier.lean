/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.Carrier
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Localized

/-! # The tube-localized selection, `carrier`, output, charge and record

New definitions, no theorem.

**Why.** The output's window record depends on decisions: the flags `M < Z_j`, the tests
`|C_j^±| ≤ Kδ` with route existence, the cheaper of the two primary candidates, and the selected
links. Each decision reads costs along roads. With the current costs these read the environment
outside every bounded tube on a null set, so the exact tube locality that `H7` consumes
(`WorldRoadInputs.locality`, the everywhere `AdmissibleRoad.locality`) fails. Here every
decision uses the localized costs of `Closure/Improvement/Localized.lean`:
* `localVertexCost`, `localSelectedCode`, `localSelectedLink`: the relative vertex-ended selection
  of `Selection.lean` with `localCost`;
* `localSelectedPrimary`: the tie rule with physical costs read on the slot box;
* the flags use `localPrimaryMinimum` and the tests use `localTransition` and the localized routes;
* every meeting is `Closure.Improvement.localTransitionMeeting` (local fallback), so the
  route pieces on the baseline and spare roads stay near their transition on every sample.
Every piece is otherwise the record of an input road, exactly as in `Carrier.lean`. The physical
walk is the same as the current one on the tracking event; its costs in the original environment
enter only the accounting (`H8`), which is an almost-sure identity.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Output

open Integrator Recipes Deterministic.Slots Deterministic.Replacement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-! ### The localized selection -/

/-- The localized cost of an eligible relative code (`localCost` of a realizing crossing). -/
def localVertexCost (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) (κ : RelCode) : ℝ :=
  if h : VertexEligible I w j row ω κ then
    Closure.Improvement.localCost hPF hp hMoment hμ I w j row ω h.choose_spec.choose else 0

/-- **The localized selected relative code**: first minimizer of `localVertexCost`. -/
def localSelectedCode (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    Option RelCode :=
  Recipes.Output.firstMinimum (VertexEligible I w j row ω)
    (localVertexCost hPF hp hMoment hμ I w j row ω)

/-- **The localized selected vertex-ended link**: occurrences and lattice walk. -/
def localSelectedLink (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    Option ((ℤ × ℤ) × SIPath) :=
  (localSelectedCode hPF hp hMoment hμ I w j row ω).bind fun κ =>
    if h : VertexEligible I w j row ω κ then
      some (((absCode I w j row ω κ).1, (absCode I w j row ω κ).2.1), ⟨_, _, h.choose⟩)
    else none

/-! ### Localized primary slots -/

/-- The localized selected link of primary slot `i`. -/
def localPrimaryRoute (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    Option ((ℤ × ℤ) × SIPath) :=
  localSelectedLink hPF hp hMoment hμ I (Closure.Improvement.primaryKey o) i
    (Recipes.Primary.primaryRow I i) ω

/-- The localized crossing candidate (`totalPrimaryCrossing`). -/
def localCrossingPiece (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    grid.Walk (cutVertex I o i ω) (cutVertex I o (i + 1) ω) :=
  totalPrimaryCrossing (Closure.Improvement.baselineRoad I o ω) (walls I o ω)
    (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
    (offsets I o ω) (Recipes.Output.two_cutRadius_lt_one I) i
    (localPrimaryRoute hPF hp hMoment hμ I o i ω)

/-- The localized tie rule: the cheaper candidate with physical costs read on the slot box, the
baseline on ties. -/
def localSelectedPrimary (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    grid.Walk (cutVertex I o i ω) (cutVertex I o (i + 1) ω) :=
  selectPrimary
    (walkCost (Closure.Improvement.maskedEnvironment I (Closure.Improvement.primaryKey o)
      (Closure.Improvement.slotBox I (Closure.Improvement.primaryKey o) i) ω)
      (baselinePiece I o i ω) : ℝ)
    (walkCost (Closure.Improvement.maskedEnvironment I (Closure.Improvement.primaryKey o)
      (Closure.Improvement.slotBox I (Closure.Improvement.primaryKey o) i) ω)
      (localCrossingPiece hPF hp hMoment hμ I o i ω) : ℝ)
    (baselinePiece I o i ω) (localCrossingPiece hPF hp hMoment hμ I o i ω)

/-- The localized total primary walk of slot `i` between the bounded vertices. -/
def localPrimaryPath (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    grid.Walk (primaryVertex I o i ω).val (primaryVertex I o (i + 1) ω).val :=
  boundedSlotPath (Recipes.Output.slotRegion I o) (Recipes.Output.slotAnchor I o)
    (Recipes.Output.slotEdges I o) (fun _ u v => latticeSegment u.val v.val)
    (fun j => cutVertex I o j ω)
    (fun j => ⟨_, _, localSelectedPrimary hPF hp hMoment hμ I o j ω⟩) i

/-! ### Localized transition routes -/

/-- The localized selected link of a transition world. -/
def localTLink (I : Run P p S) (o side : Fin 2) (i J : ℤ) (y : ℝ) (ω : I.Ω) :
    Option ((ℤ × ℤ) × SIPath) :=
  localSelectedLink hPF hp hMoment hμ I (Closure.Improvement.transitionKey I o side i) J y ω

/-- The localized chain of links with the forward wall arms between them. -/
def localTChain (I : Run P p S) (o side : Fin 2) (i k : ℤ) (row : ℤ → ℝ) (ω : I.Ω) :
    ℕ → Option ((ℤ × ℤ) × (ℤ × ℤ) × SIPath)
  | 0 => (localTLink hPF hp hMoment hμ I o side i (k + 1) (row (k + 1)) ω).map
      fun q => (q.1, q.1, q.2)
  | m + 1 =>
    (localTChain I o side i k row ω m).bind fun c =>
      (localTLink hPF hp hMoment hμ I o side i (k + 1 + ((m + 1 : ℕ) : ℤ))
          (row (k + 1 + ((m + 1 : ℕ) : ℤ))) ω).bind fun l =>
        (Recipes.Output.forwardSI
            (Closure.Improvement.transitionWall I o side i (k + 1 + ((m + 1 : ℕ) : ℤ)) ω)
            c.2.1.2 l.1.1).bind fun arm =>
          (Recipes.Output.chainSI c.2.2 [arm, l.2]).map fun path => (c.1, l.1, path)

/-- The localized route of `Γ_i^-` and its spare meeting occurrence. -/
def localIncomingRoute (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : Option (ℤ × SIPath) :=
  let first := Closure.Improvement.localTransitionMeeting I o 0 i
    (Closure.Improvement.baselineRoad I o ω) 0 (i + 1) ω
  let last := Closure.Improvement.localTransitionMeeting I o 0 i
    (Closure.Improvement.spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63) ω
  (localTChain hPF hp hMoment hμ I o 0 i i (Closure.Improvement.transitionRow I 0 i) ω 61).bind
    fun c =>
    (Recipes.Output.forwardSI (Closure.Improvement.baselineRoad I o ω) (totalCut I o i ω)
        first.1).bind fun p₀ =>
      (Recipes.Output.forwardSI (Closure.Improvement.transitionWall I o 0 i (i + 1) ω) first.2
          c.1.1).bind fun p₁ =>
        (Recipes.Output.forwardSI (Closure.Improvement.transitionWall I o 0 i (i + 63) ω) c.2.1.2
            last.2).bind fun pₑ =>
          (Recipes.Output.chainSI p₀ [p₁, c.2.2, pₑ]).map fun r => (last.1, r)

/-- The localized route of `Γ_j^+` and its spare meeting occurrence. -/
def localOutgoingRoute (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) : Option (ℤ × SIPath) :=
  let k := j - 63
  let first := Closure.Improvement.localTransitionMeeting I o 1 j
    (Closure.Improvement.spareRoad I o ω) (10 * Recipes.Primary.slope I) (k + 1) ω
  let last := Closure.Improvement.localTransitionMeeting I o 1 j
    (Closure.Improvement.baselineRoad I o ω) 0 (k + 63) ω
  (localTChain hPF hp hMoment hμ I o 1 j k (Closure.Improvement.transitionRow I 1 j) ω 61).bind
    fun c =>
    (Recipes.Output.forwardSI (Closure.Improvement.transitionWall I o 1 j (k + 1) ω) first.2
        c.1.1).bind fun p₁ =>
      (Recipes.Output.forwardSI (Closure.Improvement.transitionWall I o 1 j (k + 63) ω) c.2.1.2
          last.2).bind fun pₑ =>
        (Recipes.Output.forwardSI (Closure.Improvement.baselineRoad I o ω) last.1
            (totalCut I o (j + 1) ω)).bind fun p_b =>
          (Recipes.Output.chainSI p₁ [c.2.2, pₑ, p_b]).map fun r => (first.1, r)

/-- The localized incoming arrival. -/
def localIncomingArrival (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) :
    Option (SpareArrival (Closure.Improvement.spareRoad I o ω) (primaryVertex I o k ω).val
      (cutParameter (Closure.Improvement.spareRoad I o ω) ((k + transitionLength : ℤ) : ℝ))) :=
  (localIncomingRoute hPF hp hMoment hμ I o k ω).bind fun q =>
    if h : q.2.start = (primaryVertex I o k ω).val ∧
        q.2.finish = (Closure.Improvement.spareRoad I o ω).1.1 q.1 ∧
        (q.1 : ℝ) ≤ cutParameter (Closure.Improvement.spareRoad I o ω)
          ((k + transitionLength : ℤ) : ℝ) then
      some ⟨q.1, q.2.walk.copy h.1 h.2.1, h.2.2⟩
    else none

/-- The localized outgoing departure. -/
def localOutgoingDeparture (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) :
    Option (SpareDeparture (Closure.Improvement.spareRoad I o ω)
      (cutParameter (Closure.Improvement.spareRoad I o ω) ((j + 1 - transitionLength : ℤ) : ℝ))
      (primaryVertex I o (j + 1) ω).val) :=
  (localOutgoingRoute hPF hp hMoment hμ I o j ω).bind fun q =>
    if h : q.2.start = (Closure.Improvement.spareRoad I o ω).1.1 q.1 ∧
        q.2.finish = (primaryVertex I o (j + 1) ω).val ∧
        cutParameter (Closure.Improvement.spareRoad I o ω) ((j + 1 - transitionLength : ℤ) : ℝ) ≤
          (q.1 : ℝ) then
      some ⟨q.1, q.2.walk.copy h.1 h.2.1, h.2.2⟩
    else none

/-! ### Localized tests, pieces, `carrier`, output, charge and record -/

/-- The localized slot minimum `Z`, as a field family. -/
def localZ (I : Run P p S) : Fin 2 → ℤ → I.Ω → ℝ :=
  fun o i => Closure.Improvement.localPrimaryMinimum hPF hp hMoment hμ I o i

/-- The localized incoming test: the localized charge test and the existence of the arrival. -/
def localIncomingTest (I : Run P p S) (o : Fin 2) (ω : I.Ω) (k : ℤ) : Prop :=
  |Closure.Improvement.localTransition hPF hp hMoment hμ I o 0 k ω| ≤ I.plan.Kδ ∧
    (localIncomingArrival hPF hp hMoment hμ I o k ω).isSome

/-- The localized outgoing test. -/
def localOutgoingTest (I : Run P p S) (o : Fin 2) (ω : I.Ω) (j : ℤ) : Prop :=
  |Closure.Improvement.localTransition hPF hp hMoment hμ I o 1 j ω| ≤ I.plan.Kδ ∧
    (localOutgoingDeparture hPF hp hMoment hμ I o j ω).isSome

/-- **The localized pieces at a world point.** -/
def localPieces (I : Run P p S) (o : Fin 2) (ω : I.Ω) :
    ReplacementPieces (localIncomingTest hPF hp hMoment hμ I o ω)
      (localOutgoingTest hPF hp hMoment hμ I o ω) transitionLength where
  vertex i := (primaryVertex I o i ω).val
  primary i := localPrimaryPath hPF hp hMoment hμ I o i ω
  spare := Closure.Improvement.spareRoad I o ω
  incoming i hi := (localIncomingArrival hPF hp hMoment hμ I o i ω).get hi.2
  outgoing i hi := (localOutgoingDeparture hPF hp hMoment hμ I o i ω).get hi.2

variable (R : ℕ) (hR : 64 ≤ R)

/-- The chain of the localized `carrier`. -/
abbrev localChain (I : Run P p S) (M : ℝ) (o : Fin 2) (ω : I.Ω) : WalkChain :=
  Recipes.Output.outputChainOf R hR
    (F := Recipes.Output.carrierFlag I (localZ hPF hp hMoment hμ I) M o ω)
    (localPieces hPF hp hMoment hμ I o ω) (primaryVertex_injective I o ω)

/-- The partition of the localized `carrier`. -/
abbrev localPartition (I : Run P p S) (M : ℝ) (o : Fin 2) (ω : I.Ω) : SlotPartition :=
  Recipes.Output.outputPartition R
    (Recipes.Output.carrierFlag I (localZ hPF hp hMoment hμ I) M o ω)
    (localIncomingTest hPF hp hMoment hμ I o ω) (localOutgoingTest hPF hp hMoment hμ I o ω)

/-- The block clocks of the localized `carrier`. -/
def localClock (I : Run P p S) (M : ℝ) (o : Fin 2) (ω : I.Ω) (k : ℤ) : C(ℝ, ℝ) :=
  Recipes.Output.blockClock
    (Recipes.Output.horizontal I o (localChain hPF hp hMoment hμ R hR I M o ω))
    ((localChain hPF hp hMoment hμ R hR I M o ω).starts k)
    ((localChain hPF hp hMoment hμ R hR I M o ω).starts (k + 1))
    ((localPartition hPF hp hMoment hμ R I M o ω).boundary k : ℝ)
    ((localPartition hPF hp hMoment hμ R I M o ω).boundary (k + 1) : ℝ)

/-- **The localized `carrier`** at a world point. -/
def localCarrier (I : Run P p S) (M : ℝ) (o : Fin 2) (ω : I.Ω) :
    Recipes.Output.BundledCarrier R hR where
  flag := Recipes.Output.carrierFlag I (localZ hPF hp hMoment hμ I) M o ω
  incomingTest := localIncomingTest hPF hp hMoment hμ I o ω
  outgoingTest := localOutgoingTest hPF hp hMoment hμ I o ω
  carrier :=
    { pieces := localPieces hPF hp hMoment hμ I o ω
      injective := primaryVertex_injective I o ω
      clock := localClock hPF hp hMoment hμ R hR I M o ω
      clock_start := fun k => Recipes.Output.blockClock_start _ _ _ _ _
      clock_end := fun k => Recipes.Output.blockClock_end _
        ((localChain hPF hp hMoment hμ R hR I M o ω).starts_strictMono (by omega)) _ _
      clock_mono := fun k => Recipes.Output.monotoneOn_blockClock _
        ((localChain hPF hp hMoment hμ R hR I M o ω).starts_strictMono (by omega))
        (by exact_mod_cast ((localPartition hPF hp hMoment hμ R I M o ω).boundary_strictMono
          (by omega : k < k + 1)).le) }

/-- **The localized output** (field `output`). -/
def localOutput (I : Run P p S) : ℝ → Fin 2 → I.Ω → ParametrizedWalk :=
  Recipes.Output.output I R hR (localCarrier hPF hp hMoment hμ R hR I)

/-- **The localized charge** (field `charge`). -/
def localCharge (I : Run P p S) : ℝ → Fin 2 → ℤ → I.Ω → ℝ :=
  Recipes.Output.charge I R (localZ hPF hp hMoment hμ I)
    (Closure.Improvement.localTransition hPF hp hMoment hμ I)
    (Closure.Improvement.localSpare hPF hp hMoment hμ I)

/-- **The localized field record**: `Integrator.recipeFields` with `X`,
`baseline`, `error`, `transition`, `charge` and `output` the localized ones. Access tails and the
extraction event `good` come from `RecipeData`; their rows must be `localRecipeRows`. The
record's `registration`, `reference`, `cell`, `potential` stay the old deterministic ones. -/
def localFields (I : Run P p S) {κ : Access.AccessConstants}
    (D : Integrator.RecipeData I κ R hR) : Fields I :=
  { Integrator.recipeFields hPF hp hMoment hμ I D with
    X := Closure.Improvement.localX hPF hp hMoment hμ I
    baseline := Closure.Improvement.localBaseline hPF hp hMoment hμ I
    error := Closure.Improvement.localError hPF hp hMoment hμ I
    transition := Closure.Improvement.localTransition hPF hp hMoment hμ I
    charge := localCharge hPF hp hMoment hμ R I
    output := localOutput hPF hp hMoment hμ R hR I }

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Output
