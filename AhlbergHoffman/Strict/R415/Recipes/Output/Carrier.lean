/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.PrimarySlots
public import AhlbergHoffman.Strict.R415.Recipes.Output
public import AhlbergHoffman.Strict.R415.Recipes.Primary
import Mathlib.Tactic

/-! # The output pieces, built from the world roads

The incoming and outgoing transitions `Γ^±` run from the baseline to
wall `k + 1`, through 62 links at the transition rows, to wall `k + 63` and the spare
baseline. The merged replacement is built from them. The physical clock is the running
maximum of the horizontal coordinate, affinely adjusted to the endpoint levels.

Every object is a function on the ONE world `I.Ω`, read from the world roads of
`Recipes/Primary` and the total primary slots of `PrimarySlots.lean`; every object is defined
on EVERY input:
* a transition route is a list of paths (forward baseline and wall arms, the 62 selected
  links of `Selection.lean` in the transition world, the meetings of `Recipes.Primary`)
  concatenated only when consecutive endpoints agree and every forward arm is ordered; no
  global tracking is used to derive the joins;
* an arrival (departure) exists only when its route starts (ends) at the bounded primary
  vertex and reaches the spare baseline before (after) the marked spare cut;
* the tests of the output pieces are the transition tests of the charge recipe AND the
  existence of the route (a local refinement; on the tracking event the routes exist);
* the clock of block `k` is the running maximum of the horizontal frame coordinate along the
  block, affinely adjusted to the old-slot levels, or the linear clock when the block makes no
  forward progress.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open Integrator Deterministic.Slots Deterministic.Replacement Recipes.Primary

/-! ### Concatenation of SI paths -/

/-- Concatenation of two SI paths when the first ends where the second starts. -/
def appendSI (p q : SIPath) : Option SIPath :=
  if h : p.finish = q.start then some ⟨p.start, q.finish, p.walk.append (q.walk.copy h.symm rfl)⟩
  else none

/-- Concatenation of a nonempty chain of SI paths. -/
def chainSI : SIPath → List SIPath → Option SIPath
  | p, [] => some p
  | p, q :: rest => (appendSI p q).bind fun pq => chainSI pq rest

/-- The forward portion of a road between two ordered occurrences. -/
def forwardSI (R : ParametrizedWalk) (a b : ℤ) : Option SIPath :=
  if h : a ≤ b then some ⟨_, _, Deterministic.Slots.forwardPortion R a b h⟩ else none

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}
  (I : Run P p S)

/-! ### Selected links of a transition world -/

/-- The wall `J` of the transition world `(o, side, i)`. -/
abbrev tWall (o side : Fin 2) (i J : ℤ) (ω : I.Ω) : ParametrizedWalk :=
  wall I o (transitionWorld I o side i) (transitionRetained I o) J ω

/-- The selected link code between walls `J, J + 1` of the transition world `(o, side, i)` at
row `y`, with H5's link parameters (`Recipes.Primary.link`). -/
def tLinkCode (o side : Fin 2) (i J : ℤ) (y : ℝ) (ω : I.Ω) : Option LinkCode :=
  selectedLinkCode I.f.h (transitionEnvironment I o side i ω) (tWall I o side i J ω)
    (tWall I o side i (J + 1) ω) (slopedFrame (geometry I o)) (I.n : ℝ) y (J : ℝ) ((J + 1 : ℤ) : ℝ)
    (slope I / 50) (slope I / 20)
    (center I o (transitionWorld I o side i) (transitionRetained I o) J y ω)
    (center I o (transitionWorld I o side i) (transitionRetained I o) (J + 1) y ω)

/-- The selected link with its path. -/
def tLink (o side : Fin 2) (i J : ℤ) (y : ℝ) (ω : I.Ω) : Option (LinkCode × SIPath) :=
  (tLinkCode I o side i J y ω).bind fun κ =>
    if hκ : CodeEligible (slopedFrame (geometry I o)) (I.n : ℝ) y (J : ℝ) ((J + 1 : ℤ) : ℝ)
        (slope I / 50) (slope I / 20) (tWall I o side i J ω) (tWall I o side i (J + 1) ω) κ
    then some (κ, ⟨_, _, (competitorOfCode κ hκ).path⟩) else none

/-- The chain of links at walls `k + 1, …, k + 1 + m` with the forward wall arms between
consecutive links: first code, last code and the concatenated path. -/
def tChain (o side : Fin 2) (i k : ℤ) (row : ℤ → ℝ) (ω : I.Ω) :
    ℕ → Option (LinkCode × LinkCode × SIPath)
  | 0 => (tLink I o side i (k + 1) (row (k + 1)) ω).map fun q => (q.1, q.1, q.2)
  | m + 1 =>
    (tChain o side i k row ω m).bind fun c =>
      (tLink I o side i (k + 1 + ((m + 1 : ℕ) : ℤ)) (row (k + 1 + ((m + 1 : ℕ) : ℤ))) ω).bind fun l =>
        (forwardSI (tWall I o side i (k + 1 + ((m + 1 : ℕ) : ℤ)) ω) c.2.1.2.1 l.1.1).bind fun arm =>
          (chainSI c.2.2 [arm, l.2]).map fun path => (c.1, l.1, path)

/-! ### The incoming and outgoing transition routes -/

/-- The route of `Γ_k^-` and its spare meeting occurrence. -/
def incomingRoute (o : Fin 2) (k : ℤ) (ω : I.Ω) : Option (ℤ × SIPath) :=
  let first := transitionMeeting I o 0 k (baselineRoad I o ω) 0 (k + 1) ω
  let last := transitionMeeting I o 0 k (spareRoad I o ω) (10 * slope I) (k + 63) ω
  (tChain I o 0 k k (incomingRow (slope I) k) ω 61).bind fun c =>
    (forwardSI (baselineRoad I o ω) (totalCut I o k ω) first.1).bind fun p₀ =>
      (forwardSI (tWall I o 0 k (k + 1) ω) first.2 c.1.1).bind fun p₁ =>
        (forwardSI (tWall I o 0 k (k + 63) ω) c.2.1.2.1 last.2).bind fun pₑ =>
          (chainSI p₀ [p₁, c.2.2, pₑ]).map fun r => (last.1, r)

/-- The route of `Γ_j^+` (from the spare meeting with wall `j - 62` to the cut `j + 1`) and its
spare meeting occurrence. -/
def outgoingRoute (o : Fin 2) (j : ℤ) (ω : I.Ω) : Option (ℤ × SIPath) :=
  let k := j - 63
  let first := transitionMeeting I o 1 j (spareRoad I o ω) (10 * slope I) (k + 1) ω
  let last := transitionMeeting I o 1 j (baselineRoad I o ω) 0 (k + 63) ω
  (tChain I o 1 j k (outgoingRow (slope I) k) ω 61).bind fun c =>
    (forwardSI (tWall I o 1 j (k + 1) ω) first.2 c.1.1).bind fun p₁ =>
      (forwardSI (tWall I o 1 j (k + 63) ω) c.2.1.2.1 last.2).bind fun pₑ =>
        (forwardSI (baselineRoad I o ω) last.1 (totalCut I o (j + 1) ω)).bind fun p_b =>
          (chainSI p₁ [c.2.2, pₑ, p_b]).map fun r => (first.1, r)

/-- The incoming arrival at the bounded primary vertex of slot `k`, when its route exists. -/
def incomingArrival (o : Fin 2) (k : ℤ) (ω : I.Ω) :
    Option (SpareArrival (spareRoad I o ω) (primaryVertex I o k ω).val
      (cutParameter (spareRoad I o ω) ((k + transitionLength : ℤ) : ℝ))) :=
  (incomingRoute I o k ω).bind fun q =>
    if h : q.2.start = (primaryVertex I o k ω).val ∧ q.2.finish = (spareRoad I o ω).1.1 q.1 ∧
        (q.1 : ℝ) ≤ cutParameter (spareRoad I o ω) ((k + transitionLength : ℤ) : ℝ) then
      some ⟨q.1, q.2.walk.copy h.1 h.2.1, h.2.2⟩
    else none

/-- The outgoing departure to the bounded primary vertex of slot `j + 1`, when its route
exists. -/
def outgoingDeparture (o : Fin 2) (j : ℤ) (ω : I.Ω) :
    Option (SpareDeparture (spareRoad I o ω)
      (cutParameter (spareRoad I o ω) ((j + 1 - transitionLength : ℤ) : ℝ))
      (primaryVertex I o (j + 1) ω).val) :=
  (outgoingRoute I o j ω).bind fun q =>
    if h : q.2.start = (spareRoad I o ω).1.1 q.1 ∧ q.2.finish = (primaryVertex I o (j + 1) ω).val ∧
        cutParameter (spareRoad I o ω) ((j + 1 - transitionLength : ℤ) : ℝ) ≤ (q.1 : ℝ) then
      some ⟨q.1, q.2.walk.copy h.1 h.2.1, h.2.2⟩
    else none

/-! ### Tests and pieces -/

/-- The incoming test of the output pieces: the charge recipe's test and the existence of
the arrival. -/
def carrierIncomingTest (transition : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ) (o : Fin 2) (ω : I.Ω)
    (k : ℤ) : Prop :=
  |transition o 0 k ω| ≤ I.plan.Kδ ∧ (incomingArrival I o k ω).isSome

/-- The outgoing test of the output pieces: the charge recipe's test and the existence of the
departure. -/
def carrierOutgoingTest (transition : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ) (o : Fin 2) (ω : I.Ω)
    (j : ℤ) : Prop :=
  |transition o 1 j ω| ≤ I.plan.Kδ ∧ (outgoingDeparture I o j ω).isSome

/-- The actual pieces at a world point. -/
def carrierPieces (transition : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ) (o : Fin 2) (ω : I.Ω) :
    ReplacementPieces (carrierIncomingTest I transition o ω) (carrierOutgoingTest I transition o ω)
      transitionLength where
  vertex i := (primaryVertex I o i ω).val
  primary i := primaryPath I o i ω
  spare := spareRoad I o ω
  incoming i hi := (incomingArrival I o i ω).get hi.2
  outgoing i hi := (outgoingDeparture I o i ω).get hi.2

/-! ### Block clocks -/

/-- The horizontal coordinate along a chain, in the frame of direction `o`. -/
def horizontal (o : Fin 2) (A : WalkChain) : C(ℝ, ℝ) :=
  ⟨Roads.interpolateSequence fun i =>
      (geometry I o).frame ((1 / (I.n : ℝ)) • toPlane (A.vertex i)) 0,
    Roads.continuous_interpolateSequence _⟩

/-- The linear clock from `t₀` at `a` to `t₁` at `b`. -/
def linearClock (a b t₀ t₁ : ℝ) : C(ℝ, ℝ) :=
  ⟨fun u => t₀ + (t₁ - t₀) * ((u - a) / (b - a)), by fun_prop⟩

/-- The block clock: the adjusted running maximum when the block makes forward progress,
otherwise the linear clock. -/
def blockClock (x : C(ℝ, ℝ)) (a b t₀ t₁ : ℝ) : C(ℝ, ℝ) :=
  if x a < x b then ⟨adjustedClock x a b t₀ t₁, continuous_adjustedClock x a b t₀ t₁⟩
  else linearClock a b t₀ t₁

theorem blockClock_start (x : C(ℝ, ℝ)) (a b t₀ t₁ : ℝ) : blockClock x a b t₀ t₁ a = t₀ := by
  unfold blockClock
  split_ifs
  · exact adjustedClock_start x a b t₀ t₁
  · simp [linearClock]

theorem blockClock_end (x : C(ℝ, ℝ)) {a b : ℝ} (hab : a < b) (t₀ t₁ : ℝ) :
    blockClock x a b t₀ t₁ b = t₁ := by
  unfold blockClock
  split_ifs with h
  · exact adjustedClock_end x hab.le h t₀ t₁
  · change t₀ + (t₁ - t₀) * ((b - a) / (b - a)) = t₁
    rw [div_self (sub_pos.mpr hab).ne']
    ring

theorem monotoneOn_blockClock (x : C(ℝ, ℝ)) {a b t₀ t₁ : ℝ} (hab : a < b) (ht : t₀ ≤ t₁) :
    MonotoneOn (blockClock x a b t₀ t₁) (Icc a b) := by
  unfold blockClock
  split_ifs with h
  · exact monotoneOn_adjustedClock x hab.le h ht
  · intro u _ v _ huv
    change t₀ + (t₁ - t₀) * ((u - a) / (b - a)) ≤ t₀ + (t₁ - t₀) * ((v - a) / (b - a))
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht)
    exact div_le_div_of_nonneg_right (sub_le_sub_right huv a) (sub_pos.mpr hab).le

/-! ### The output pieces and the output -/

variable (R : ℕ) (hR : 64 ≤ R)

/-- The flag predicate of the output pieces: the charge recipe's flag. -/
abbrev carrierFlag (Z : Fin 2 → ℤ → I.Ω → ℝ) (M : ℝ) (o : Fin 2) (ω : I.Ω) : ℤ → Prop :=
  fun j => M < Z o j ω

/-- The chain of the output pieces at a world point. -/
abbrev carrierChain (Z : Fin 2 → ℤ → I.Ω → ℝ) (transition : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ)
    (M : ℝ) (o : Fin 2) (ω : I.Ω) : WalkChain :=
  outputChainOf R hR (F := carrierFlag I Z M o ω) (carrierPieces I transition o ω)
    (primaryVertex_injective I o ω)

/-- The partition of the output pieces at a world point. -/
abbrev carrierPartition (Z : Fin 2 → ℤ → I.Ω → ℝ) (transition : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ)
    (M : ℝ) (o : Fin 2) (ω : I.Ω) : SlotPartition :=
  outputPartition R (carrierFlag I Z M o ω) (carrierIncomingTest I transition o ω)
    (carrierOutgoingTest I transition o ω)

/-- The block clocks of the output pieces. -/
def carrierClock (Z : Fin 2 → ℤ → I.Ω → ℝ) (transition : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ)
    (M : ℝ) (o : Fin 2) (ω : I.Ω) (k : ℤ) : C(ℝ, ℝ) :=
  blockClock (horizontal I o (carrierChain I R hR Z transition M o ω))
    ((carrierChain I R hR Z transition M o ω).starts k)
    ((carrierChain I R hR Z transition M o ω).starts (k + 1))
    ((carrierPartition I R Z transition M o ω).boundary k : ℝ)
    ((carrierPartition I R Z transition M o ω).boundary (k + 1) : ℝ)

/-- **The `OutputCarrier` at a world point**, built from the world roads. -/
def carrier (Z : Fin 2 → ℤ → I.Ω → ℝ) (transition : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ)
    (M : ℝ) (o : Fin 2) (ω : I.Ω) : BundledCarrier R hR where
  flag := carrierFlag I Z M o ω
  incomingTest := carrierIncomingTest I transition o ω
  outgoingTest := carrierOutgoingTest I transition o ω
  carrier :=
    { pieces := carrierPieces I transition o ω
      injective := primaryVertex_injective I o ω
      clock := carrierClock I R hR Z transition M o ω
      clock_start := fun k => blockClock_start _ _ _ _ _
      clock_end := fun k => blockClock_end _
        ((carrierChain I R hR Z transition M o ω).starts_strictMono (by omega)) _ _
      clock_mono := fun k => monotoneOn_blockClock _
        ((carrierChain I R hR Z transition M o ω).starts_strictMono (by omega))
        (by exact_mod_cast ((carrierPartition I R Z transition M o ω).boundary_strictMono
          (by omega : k < k + 1)).le) }

/-- **The output recipe on the world roads**: the improved road of direction `o` at cap `M`. -/
def outputOnWorld (Z : Fin 2 → ℤ → I.Ω → ℝ) (transition : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ) :
    ℝ → Fin 2 → I.Ω → ParametrizedWalk :=
  output I R hR (carrier I R hR Z transition)

end AhlbergHoffman.Strict.R415.Recipes.Output
