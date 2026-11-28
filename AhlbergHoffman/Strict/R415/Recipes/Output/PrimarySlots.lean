/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.Selection
public import AhlbergHoffman.Strict.R415.Recipes.Primary.Tracking
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.TotalPrimary
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Regions
import Mathlib.Tactic

/-! # Total primary slots of the output on the common world

The slot regions, the canonical cuts `c_i` by the local occurrence rule, and the two
physical candidates with forward attachments (the cheaper one, with ties kept on the baseline,
is selected; the selected link is the first minimizer).

Everything is a function on the ONE world `I.Ω`, read from the world roads of
`Recipes/Primary/Worlds.lean` (`baselineRoad`, `primaryWall`, `primaryEnvironment`) with the
windows of H5's canonical cuts (`cutRadius`, `heightRadius`, `wallOffset`):
* `totalCut`: the total cut occurrence (the canonical meeting when the window is
  nonempty, else the first baseline occurrence at the nominal cut); ordered on every input;
* `primaryVertex`: the cut vertex when it lies in its slot region, else the lattice anchor
  `i • period` (the bounded version). Slot regions are disjoint, so these vertices are
  pairwise distinct on every input (`primaryVertex_injective`);
* `primaryRoute`: the selected first-minimizing link of the slot (`Selection.lean`);
* `selectedPrimary`: the baseline piece or the attached crossing, the cheaper in physical
  cost with ties on the baseline (gauges cancel between the two candidates, so the choice
  reads no gauge);
* `primaryPath`: its bounded version (`boundedSlotPath`): the selected walk when its
  endpoints are the bounded vertices and its edges lie in the slot edge region, otherwise the
  lattice segment.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open Integrator Deterministic.Slots Recipes.Primary

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}
  (I : Run P p S)

/-- The tracking radius `r = s/1000` of the input roads. -/
def trackRadius : ℝ := slope I / 1000

theorem trackRadius_nonneg : 0 ≤ trackRadius I := by
  unfold trackRadius
  have := slope_nonneg I
  positivity

theorem twenty_trackRadius_lt_one : 20 * trackRadius I < 1 := by
  unfold trackRadius
  have : slope I < 1 / 4 := geometry_s_lt_real I.plan.g
  linarith

theorem two_cutRadius_lt_one : 2 * cutRadius I < 1 := by
  unfold cutRadius
  have : slope I < 1 / 4 := geometry_s_lt_real I.plan.g
  linarith

/-! ### Total cuts and bounded vertices -/

/-- The primary walls of direction `o` at a world point. -/
abbrev walls (o : Fin 2) (ω : I.Ω) : ℤ → ParametrizedWalk := fun j => primaryWall I o j ω

/-- The wall offsets of the primary world. -/
abbrev offsets (o : Fin 2) (ω : I.Ω) : ℤ → ℝ := fun j => wallOffset I o primaryWorld j ω

/-- The total cut occurrence of slot `i` on the baseline. -/
def totalCut (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℤ :=
  primaryCutOccurrence (baselineRoad I o ω) (walls I o ω i) i (slope I) (offsets I o ω i)
    (cutRadius I) (heightRadius I)

/-- The total cut vertex of slot `i`. -/
def cutVertex (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℤ × ℤ :=
  totalPrimaryVertex (baselineRoad I o ω) (walls I o ω) (slope I) (cutRadius I) (heightRadius I)
    (offsets I o ω) i

/-- The vertex region of slot `i` (det8 `slotVertexRegion`). -/
abbrev slotRegion (o : Fin 2) (i : ℤ) : Set (ℤ × ℤ) :=
  slotVertexRegion (networkFrame (geometry I o)) (I.n : ℝ) (trackRadius I) i

theorem networkFrame_period (o : Fin 2) :
    networkFrame (geometry I o) ((1 / (I.n : ℝ)) • toPlane (improvedPeriod I o)) =
      Pi.single 0 1 := by
  have hn : (I.n : ℝ) ≠ 0 := by exact_mod_cast I.n.ne_zero
  rw [toPlane_improvedPeriod, smul_smul, one_div_mul_cancel hn, one_smul,
    networkFrame_directionA]

/-- The lattice anchor of slot `i`: `i` periods. -/
def slotAnchor (o : Fin 2) (i : ℤ) : slotRegion I o i :=
  ⟨i • improvedPeriod I o, slot_anchor_mem _ _ _ (trackRadius_nonneg I) _ (networkFrame_period I o) i⟩

/-- Distinct slot regions are disjoint. -/
theorem slotRegion_eq_of_mem {o : Fin 2} {i j : ℤ} {x : ℤ × ℤ} (hi : x ∈ slotRegion I o i)
    (hj : x ∈ slotRegion I o j) : i = j := by
  have h1 := abs_le.mp hi.1
  have h2 := abs_le.mp hj.1
  have hr := twenty_trackRadius_lt_one I
  have hlt : |((i - j : ℤ) : ℝ)| < 1 := by
    rw [abs_lt]
    push_cast
    constructor <;> linarith
  have hz : |i - j| < 1 := by exact_mod_cast hlt
  have := abs_lt.mp hz
  omega

/-- The bounded primary vertex of slot `i`. -/
def primaryVertex (o : Fin 2) (i : ℤ) (ω : I.Ω) : slotRegion I o i :=
  boundedSlotVertex (slotRegion I o) (slotAnchor I o) (fun j => cutVertex I o j ω) i

/-- **Bounded primary vertices are pairwise distinct on every input.** -/
theorem primaryVertex_injective (o : Fin 2) (ω : I.Ω) :
    Function.Injective fun i => (primaryVertex I o i ω).val := by
  intro i j h
  have h' : (primaryVertex I o i ω).val = (primaryVertex I o j ω).val := h
  have hj : (primaryVertex I o i ω).val ∈ slotRegion I o j := by
    rw [h']
    exact (primaryVertex I o j ω).property
  exact slotRegion_eq_of_mem I (primaryVertex I o i ω).property hj

/-! ### The selected link and the two candidates -/

/-- The selected link code of primary slot `i`: H5's link class between primary walls `i`,
`i + 1` at the midpoint row, in the primary world. -/
def primaryRouteCode (o : Fin 2) (i : ℤ) (ω : I.Ω) : Option LinkCode :=
  selectedLinkCode I.f.h (primaryEnvironment I o ω) (walls I o ω i) (walls I o ω (i + 1))
    (slopedFrame (geometry I o)) (I.n : ℝ) (primaryRow I i) (i : ℝ) ((i + 1 : ℤ) : ℝ)
    (slope I / 50) (slope I / 20)
    (center I o primaryWorld (primaryRetained I o) i (primaryRow I i) ω)
    (center I o primaryWorld (primaryRetained I o) (i + 1) (primaryRow I i) ω)

/-- The selected route in the form consumed by det8's total crossing. -/
def primaryRoute (o : Fin 2) (i : ℤ) (ω : I.Ω) : Option ((ℤ × ℤ) × SIPath) :=
  (primaryRouteCode I o i ω).bind fun κ =>
    if hκ : CodeEligible (slopedFrame (geometry I o)) (I.n : ℝ) (primaryRow I i) (i : ℝ)
        ((i + 1 : ℤ) : ℝ) (slope I / 50) (slope I / 20) (walls I o ω i) (walls I o ω (i + 1)) κ
    then some ((κ.1, κ.2.1), ⟨_, _, (competitorOfCode κ hκ).path⟩) else none

/-- The baseline candidate of slot `i` between the two total cuts. -/
def baselinePiece (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    grid.Walk (cutVertex I o i ω) (cutVertex I o (i + 1) ω) :=
  totalPrimaryBaseline (baselineRoad I o ω) (walls I o ω) (slope I) (cutRadius I)
    (heightRadius I) (offsets I o ω) (two_cutRadius_lt_one I) i

/-- The crossing candidate of slot `i`: the selected route with forward wall attachments,
or the baseline when the route is absent or fails the attachment tests. -/
def crossingPiece (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    grid.Walk (cutVertex I o i ω) (cutVertex I o (i + 1) ω) :=
  totalPrimaryCrossing (baselineRoad I o ω) (walls I o ω) (slope I) (cutRadius I)
    (heightRadius I) (offsets I o ω) (two_cutRadius_lt_one I) i (primaryRoute I o i ω)

/-- The tie-rule primary walk: the cheaper candidate in physical cost, the baseline on ties.
Both candidates join the same two cuts. -/
def selectedPrimary (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    grid.Walk (cutVertex I o i ω) (cutVertex I o (i + 1) ω) :=
  selectPrimary (walkCost (primaryEnvironment I o ω) (baselinePiece I o i ω) : ℝ)
    (walkCost (primaryEnvironment I o ω) (crossingPiece I o i ω) : ℝ)
    (baselinePiece I o i ω) (crossingPiece I o i ω)

/-- The slot edge region (det8 `slotEdgeRegion`). -/
abbrev slotEdges (o : Fin 2) (i : ℤ) : Set Edge :=
  slotEdgeRegion (networkFrame (geometry I o)) (I.n : ℝ) (slope I) i

/-- **The total primary walk of slot `i`** between the bounded vertices. -/
def primaryPath (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    grid.Walk (primaryVertex I o i ω).val (primaryVertex I o (i + 1) ω).val :=
  boundedSlotPath (slotRegion I o) (slotAnchor I o) (slotEdges I o)
    (fun _ u v => latticeSegment u.val v.val) (fun j => cutVertex I o j ω)
    (fun j => ⟨_, _, selectedPrimary I o j ω⟩) i

end AhlbergHoffman.Strict.R415.Recipes.Output
