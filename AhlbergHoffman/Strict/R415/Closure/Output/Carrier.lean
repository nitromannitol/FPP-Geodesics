/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.Selection
public import AhlbergHoffman.Strict.R415.Recipes.Output.Carrier
public import AhlbergHoffman.Strict.R415.Integrator.RecipeData

/-! # The output `carrier`, the output, the charge and the field record on the aligned roads

New definitions, no theorem except the definitional injectivity of the bounded primary vertices
(needed to build the `carrier`).

These are the definitions of `Recipes/Output/PrimarySlots.lean` and `Carrier.lean` with every road
replaced by the aligned realization of `Closure/Improvement/Realization.lean` and every link
selected by `Closure.Output.selectedLink` (the relative vertex-ended selection of the class of
`Links.X`). Realization-independent definitions are reused unchanged: `primaryCutOccurrence`,
`totalPrimaryVertex`, `totalPrimaryBaseline`, `totalPrimaryCrossing`,
`boundedSlotVertex`, `boundedSlotPath`, `selectPrimary`, `latticeSegment`; the output's
`slotRegion`, `slotAnchor`, `slotEdges`, `appendSI`, `chainSI`, `forwardSI`, `horizontal`,
`blockClock`, `carrierFlag`, `outputChainOf`, `outputPartition`, `BundledCarrier`, `output`,
`charge`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Output

open Integrator Recipes Deterministic.Slots Deterministic.Replacement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Total primary slots -/

/-- The aligned primary walls of direction `o`. -/
abbrev walls (I : Run P p S) (o : Fin 2) (ω : I.Ω) : ℤ → ParametrizedWalk :=
  fun j => Closure.Improvement.primaryWall I o j ω

/-- The aligned wall height offsets of the primary world. -/
abbrev offsets (I : Run P p S) (o : Fin 2) (ω : I.Ω) : ℤ → ℝ :=
  fun j => Closure.Improvement.wallHeight I (Closure.Improvement.primaryKey o) j ω

/-- The total cut occurrence of slot `i` on the aligned baseline. -/
def totalCut (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℤ :=
  primaryCutOccurrence (Closure.Improvement.baselineRoad I o ω) (walls I o ω i) i
    (Recipes.Primary.slope I) (offsets I o ω i) (Recipes.Primary.cutRadius I)
    (Recipes.Primary.heightRadius I)

/-- The total cut vertex of slot `i`. -/
def cutVertex (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℤ × ℤ :=
  totalPrimaryVertex (Closure.Improvement.baselineRoad I o ω) (walls I o ω)
    (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
    (offsets I o ω) i

/-- The bounded primary vertex of slot `i` (the cut vertex in its slot region, else the anchor). -/
def primaryVertex (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    Recipes.Output.slotRegion I o i :=
  boundedSlotVertex (Recipes.Output.slotRegion I o) (Recipes.Output.slotAnchor I o)
    (fun j => cutVertex I o j ω) i

/-- Bounded primary vertices are pairwise distinct on every input (slot regions are disjoint). -/
theorem primaryVertex_injective (I : Run P p S) (o : Fin 2) (ω : I.Ω) :
    Function.Injective fun i => (primaryVertex I o i ω).val := by
  intro i j h
  have h' : (primaryVertex I o i ω).val = (primaryVertex I o j ω).val := h
  have hj : (primaryVertex I o i ω).val ∈ Recipes.Output.slotRegion I o j := by
    rw [h']
    exact (primaryVertex I o j ω).property
  exact Recipes.Output.slotRegion_eq_of_mem I (primaryVertex I o i ω).property hj

/-- The aligned baseline candidate of slot `i`. -/
def baselinePiece (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    grid.Walk (cutVertex I o i ω) (cutVertex I o (i + 1) ω) :=
  totalPrimaryBaseline (Closure.Improvement.baselineRoad I o ω) (walls I o ω)
    (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
    (offsets I o ω) (Recipes.Output.two_cutRadius_lt_one I) i

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The selected link of primary slot `i`: walls `i, i+1` of the primary world of direction `o`
at the midpoint row, the class of `Links.X (primaryLink o) i`. -/
def primaryRoute (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : Option ((ℤ × ℤ) × SIPath) :=
  selectedLink hPF hp hMoment hμ I (Closure.Improvement.primaryKey o) i
    (Recipes.Primary.primaryRow I i) ω

/-- The crossing candidate: the selected link with forward wall attachments, or the baseline
when the link is absent or fails the attachment tests (det8 `totalPrimaryCrossing`). -/
def crossingPiece (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    grid.Walk (cutVertex I o i ω) (cutVertex I o (i + 1) ω) :=
  totalPrimaryCrossing (Closure.Improvement.baselineRoad I o ω) (walls I o ω)
    (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
    (offsets I o ω) (Recipes.Output.two_cutRadius_lt_one I) i (primaryRoute hPF hp hMoment hμ I o i ω)

/-- The tie-rule primary walk: the cheaper candidate in physical cost, the baseline on ties. -/
def selectedPrimary (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    grid.Walk (cutVertex I o i ω) (cutVertex I o (i + 1) ω) :=
  selectPrimary
    (walkCost (Closure.Improvement.primaryEnvironment I o ω) (baselinePiece I o i ω) : ℝ)
    (walkCost (Closure.Improvement.primaryEnvironment I o ω)
      (crossingPiece hPF hp hMoment hμ I o i ω) : ℝ)
    (baselinePiece I o i ω) (crossingPiece hPF hp hMoment hμ I o i ω)

/-- The total primary walk of slot `i` between the bounded vertices. -/
def primaryPath (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    grid.Walk (primaryVertex I o i ω).val (primaryVertex I o (i + 1) ω).val :=
  boundedSlotPath (Recipes.Output.slotRegion I o) (Recipes.Output.slotAnchor I o)
    (Recipes.Output.slotEdges I o) (fun _ u v => latticeSegment u.val v.val)
    (fun j => cutVertex I o j ω) (fun j => ⟨_, _, selectedPrimary hPF hp hMoment hμ I o j ω⟩) i

/-! ### Transition routes -/

/-- The selected link between the absolute walls `J, J+1` of the transition world `(o, side, i)`
at the start-relative row `y`. -/
def tLink (I : Run P p S) (o side : Fin 2) (i J : ℤ) (y : ℝ) (ω : I.Ω) :
    Option ((ℤ × ℤ) × SIPath) :=
  selectedLink hPF hp hMoment hμ I (Closure.Improvement.transitionKey I o side i) J y ω

/-- The chain of selected links at walls `k + 1, …, k + 1 + m` with the forward wall arms
between consecutive links: the first link's occurrences, the last link's occurrences, the path. -/
def tChain (I : Run P p S) (o side : Fin 2) (i k : ℤ) (row : ℤ → ℝ) (ω : I.Ω) :
    ℕ → Option ((ℤ × ℤ) × (ℤ × ℤ) × SIPath)
  | 0 => (tLink hPF hp hMoment hμ I o side i (k + 1) (row (k + 1)) ω).map fun q => (q.1, q.1, q.2)
  | m + 1 =>
    (tChain I o side i k row ω m).bind fun c =>
      (tLink hPF hp hMoment hμ I o side i (k + 1 + ((m + 1 : ℕ) : ℤ))
          (row (k + 1 + ((m + 1 : ℕ) : ℤ))) ω).bind fun l =>
        (Recipes.Output.forwardSI
            (Closure.Improvement.transitionWall I o side i (k + 1 + ((m + 1 : ℕ) : ℤ)) ω)
            c.2.1.2 l.1.1).bind fun arm =>
          (Recipes.Output.chainSI c.2.2 [arm, l.2]).map fun path => (c.1, l.1, path)

/-- The route of `Γ_i^-` and its spare meeting occurrence: baseline from the total cut to the
meeting with wall `i+1`, the 62 links at the incoming rows, wall `i+63` to the spare meeting. -/
def incomingRoute (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : Option (ℤ × SIPath) :=
  let first := Closure.Improvement.transitionMeeting I o 0 i
    (Closure.Improvement.baselineRoad I o ω) 0 (i + 1) ω
  let last := Closure.Improvement.transitionMeeting I o 0 i
    (Closure.Improvement.spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63) ω
  (tChain hPF hp hMoment hμ I o 0 i i (Closure.Improvement.transitionRow I 0 i) ω 61).bind fun c =>
    (Recipes.Output.forwardSI (Closure.Improvement.baselineRoad I o ω) (totalCut I o i ω)
        first.1).bind fun p₀ =>
      (Recipes.Output.forwardSI (Closure.Improvement.transitionWall I o 0 i (i + 1) ω) first.2
          c.1.1).bind fun p₁ =>
        (Recipes.Output.forwardSI (Closure.Improvement.transitionWall I o 0 i (i + 63) ω) c.2.1.2
            last.2).bind fun pₑ =>
          (Recipes.Output.chainSI p₀ [p₁, c.2.2, pₑ]).map fun r => (last.1, r)

/-- The route of `Γ_j^+` (from the spare meeting with wall `j − 62` to the cut `j + 1`) and its
spare meeting occurrence. -/
def outgoingRoute (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) : Option (ℤ × SIPath) :=
  let k := j - 63
  let first := Closure.Improvement.transitionMeeting I o 1 j
    (Closure.Improvement.spareRoad I o ω) (10 * Recipes.Primary.slope I) (k + 1) ω
  let last := Closure.Improvement.transitionMeeting I o 1 j
    (Closure.Improvement.baselineRoad I o ω) 0 (k + 63) ω
  (tChain hPF hp hMoment hμ I o 1 j k (Closure.Improvement.transitionRow I 1 j) ω 61).bind fun c =>
    (Recipes.Output.forwardSI (Closure.Improvement.transitionWall I o 1 j (k + 1) ω) first.2
        c.1.1).bind fun p₁ =>
      (Recipes.Output.forwardSI (Closure.Improvement.transitionWall I o 1 j (k + 63) ω) c.2.1.2
          last.2).bind fun pₑ =>
        (Recipes.Output.forwardSI (Closure.Improvement.baselineRoad I o ω) last.1
            (totalCut I o (j + 1) ω)).bind fun p_b =>
          (Recipes.Output.chainSI p₁ [c.2.2, pₑ, p_b]).map fun r => (first.1, r)

/-- The incoming arrival at the bounded primary vertex of slot `k`, when its route exists and
reaches the spare baseline before the marked spare cut `k + 64`. -/
def incomingArrival (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) :
    Option (SpareArrival (Closure.Improvement.spareRoad I o ω) (primaryVertex I o k ω).val
      (cutParameter (Closure.Improvement.spareRoad I o ω) ((k + transitionLength : ℤ) : ℝ))) :=
  (incomingRoute hPF hp hMoment hμ I o k ω).bind fun q =>
    if h : q.2.start = (primaryVertex I o k ω).val ∧
        q.2.finish = (Closure.Improvement.spareRoad I o ω).1.1 q.1 ∧
        (q.1 : ℝ) ≤ cutParameter (Closure.Improvement.spareRoad I o ω)
          ((k + transitionLength : ℤ) : ℝ) then
      some ⟨q.1, q.2.walk.copy h.1 h.2.1, h.2.2⟩
    else none

/-- The outgoing departure to the bounded primary vertex of slot `j + 1`, when its route exists
and leaves the spare baseline after the marked spare cut `j + 1 − 64`. -/
def outgoingDeparture (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) :
    Option (SpareDeparture (Closure.Improvement.spareRoad I o ω)
      (cutParameter (Closure.Improvement.spareRoad I o ω) ((j + 1 - transitionLength : ℤ) : ℝ))
      (primaryVertex I o (j + 1) ω).val) :=
  (outgoingRoute hPF hp hMoment hμ I o j ω).bind fun q =>
    if h : q.2.start = (Closure.Improvement.spareRoad I o ω).1.1 q.1 ∧
        q.2.finish = (primaryVertex I o (j + 1) ω).val ∧
        cutParameter (Closure.Improvement.spareRoad I o ω) ((j + 1 - transitionLength : ℤ) : ℝ) ≤
          (q.1 : ℝ) then
      some ⟨q.1, q.2.walk.copy h.1 h.2.1, h.2.2⟩
    else none

/-! ### Tests, pieces, `carrier`, output, charge and fields -/

/-- The aligned slot minimum `Z`, as a field family. -/
def alignedZ (I : Run P p S) : Fin 2 → ℤ → I.Ω → ℝ :=
  fun o i => Closure.Improvement.primaryMinimum hPF hp hMoment hμ I o i

/-- The `carrier`'s incoming test: the aligned charge test and the existence of the arrival. -/
def incomingTest (I : Run P p S) (o : Fin 2) (ω : I.Ω) (k : ℤ) : Prop :=
  |Closure.Improvement.transition hPF hp hMoment hμ I o 0 k ω| ≤ I.plan.Kδ ∧
    (incomingArrival hPF hp hMoment hμ I o k ω).isSome

/-- The `carrier`'s outgoing test: the aligned charge test and the existence of the departure. -/
def outgoingTest (I : Run P p S) (o : Fin 2) (ω : I.Ω) (j : ℤ) : Prop :=
  |Closure.Improvement.transition hPF hp hMoment hμ I o 1 j ω| ≤ I.plan.Kδ ∧
    (outgoingDeparture hPF hp hMoment hμ I o j ω).isSome

/-- **The aligned pieces at a world point.** -/
def pieces (I : Run P p S) (o : Fin 2) (ω : I.Ω) :
    ReplacementPieces (incomingTest hPF hp hMoment hμ I o ω) (outgoingTest hPF hp hMoment hμ I o ω)
      transitionLength where
  vertex i := (primaryVertex I o i ω).val
  primary i := primaryPath hPF hp hMoment hμ I o i ω
  spare := Closure.Improvement.spareRoad I o ω
  incoming i hi := (incomingArrival hPF hp hMoment hμ I o i ω).get hi.2
  outgoing i hi := (outgoingDeparture hPF hp hMoment hμ I o i ω).get hi.2

variable (R : ℕ) (hR : 64 ≤ R)

/-- The chain of the aligned `carrier`. -/
abbrev chain (I : Run P p S) (M : ℝ) (o : Fin 2) (ω : I.Ω) : WalkChain :=
  Recipes.Output.outputChainOf R hR
    (F := Recipes.Output.carrierFlag I (alignedZ hPF hp hMoment hμ I) M o ω)
    (pieces hPF hp hMoment hμ I o ω) (primaryVertex_injective I o ω)

/-- The partition of the aligned `carrier`. -/
abbrev partition (I : Run P p S) (M : ℝ) (o : Fin 2) (ω : I.Ω) : SlotPartition :=
  Recipes.Output.outputPartition R (Recipes.Output.carrierFlag I (alignedZ hPF hp hMoment hμ I) M o ω)
    (incomingTest hPF hp hMoment hμ I o ω) (outgoingTest hPF hp hMoment hμ I o ω)

/-- The block clocks of the aligned `carrier` (the adjusted running maximum of the horizontal
coordinate). -/
def clock (I : Run P p S) (M : ℝ) (o : Fin 2) (ω : I.Ω) (k : ℤ) : C(ℝ, ℝ) :=
  Recipes.Output.blockClock (Recipes.Output.horizontal I o (chain hPF hp hMoment hμ R hR I M o ω))
    ((chain hPF hp hMoment hμ R hR I M o ω).starts k)
    ((chain hPF hp hMoment hμ R hR I M o ω).starts (k + 1))
    ((partition hPF hp hMoment hμ R I M o ω).boundary k : ℝ)
    ((partition hPF hp hMoment hμ R I M o ω).boundary (k + 1) : ℝ)

/-- **The aligned `carrier`** at a world point. -/
def carrier (I : Run P p S) (M : ℝ) (o : Fin 2) (ω : I.Ω) :
    Recipes.Output.BundledCarrier R hR where
  flag := Recipes.Output.carrierFlag I (alignedZ hPF hp hMoment hμ I) M o ω
  incomingTest := incomingTest hPF hp hMoment hμ I o ω
  outgoingTest := outgoingTest hPF hp hMoment hμ I o ω
  carrier :=
    { pieces := pieces hPF hp hMoment hμ I o ω
      injective := primaryVertex_injective I o ω
      clock := clock hPF hp hMoment hμ R hR I M o ω
      clock_start := fun k => Recipes.Output.blockClock_start _ _ _ _ _
      clock_end := fun k => Recipes.Output.blockClock_end _
        ((chain hPF hp hMoment hμ R hR I M o ω).starts_strictMono (by omega)) _ _
      clock_mono := fun k => Recipes.Output.monotoneOn_blockClock _
        ((chain hPF hp hMoment hμ R hR I M o ω).starts_strictMono (by omega))
        (by exact_mod_cast ((partition hPF hp hMoment hμ R I M o ω).boundary_strictMono
          (by omega : k < k + 1)).le) }

/-- **The aligned output** (field `output`): the improved road of direction `o` at cap `M`. -/
def alignedOutput (I : Run P p S) : ℝ → Fin 2 → I.Ω → ParametrizedWalk :=
  Recipes.Output.output I R hR (carrier hPF hp hMoment hμ R hR I)

/-- **The aligned charge** (field `charge`): the replacement rule's stationary charge from the
aligned `Z`, transitions and signed spare periods. -/
def alignedCharge (I : Run P p S) : ℝ → Fin 2 → ℤ → I.Ω → ℝ :=
  Recipes.Output.charge I R (alignedZ hPF hp hMoment hμ I)
    (Closure.Improvement.transition hPF hp hMoment hμ I) (Closure.Improvement.spare hPF hp hMoment hμ I)

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Output
