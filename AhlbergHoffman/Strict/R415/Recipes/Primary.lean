/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Primary.Worlds
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Fractional
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Transitions

/-! # Recipes for the improvement fields `baseline`, `error`, `transition` (H5)

Every field is a function on the ONE world `I.Ω` of `Integrator/Data.lean`.

**Outside input is a parameter.** The recipes take `G : I.Λ → I.Ω → ℝ`, the
integrator's fixed label gauges. No recipe reads the integrator's link family `X`.

**Label convention (interface to the potential recipe).** The marked cut `k` of
wall `j` of world `w` in direction `o` carries the label `wallLabel I o w j k`
`= (w, wallCopy I o w j, k, 0)`; the spare baseline's marked cut `k` in comparison
world `w` carries `spareLabel I o w k`.
The potential of such a label must be the calibration at that marked cut of the
road realized by `wall`, `spareRoad`, `baselineRoad` of `Recipes/Primary/Worlds.lean`.

**Fields.** With `β = I.β` and the physical slot:
* `baseline G o i = B_i`: normalized corrected cost of the primary baseline from
  the cut `c_i` to `c_{i+1}`, endpoint gauges `g_i, g_{i+1}`;
* `L_i`: normalized corrected cost of the forward
  wall–link–wall crossing, the link being the link minimum at row
  `(i + 1/2) s`, with the same endpoint gauges;
* `error G o i = E_i`: the two normalized residual wall movements of slot `i`, from
  `c_i` to the left link center and from the right center to `c_{i+1}`. Then
  `L_i = X_i/β + E_i`, where `X_i` is the slot-`i` link minimum corrected at its two
  centers, so the Data.lean formula `Z o i = min (baseline o i) (X (primaryLink o) i/β +
  error o i)` is `Z_i = min(B_i, L_i)` exactly when the integrator's
  slot-indexed link `X (primaryLink o) i` equals `X_i`;
* `transition G o 0 i = C_i^-` and `transition G o 1 i = C_i^+`: normalized total
  corrected costs of the incoming and outgoing forward transitions, with `g_i` (resp.
  `g_{i+1}`) at the primary end and the
  spare compatible gauge `H_s` at the spare end; all intermediate gauges telescope.
The tie rule retaining the baseline does not change `Z = min(B, L)`;
it selects the physical path, recorded by `Deterministic.Slots.selectPrimary`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Primary

open Integrator Deterministic.Slots

/-! ### Canonical meetings and link minima (measure-free) -/

/-- The first-pair meeting of two roads in a closed parameter window, or `(0, 0)`
when the window has no common vertex. -/
def meetPair (R W : ParametrizedWalk) (a b c d : ℝ) : ℤ × ℤ :=
  if h : ∃ i j, P1.windowMeeting a b c d (R, W) i j then
    P1.canonicalWindowPair a b c d ⟨(R, W), h⟩ else (0, 0)

/-- The center-adjusted raw cost of a vertex-ended link competitor, from the center
occurrence `a` of the left wall to the center occurrence `b` of the right wall; the
gauges at the attachments cancel. -/
def linkValue (h : Plane →L[ℝ] ℝ) (ω : Config) {W₀ W₁ : ParametrizedWalk}
    {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {n row L U band back : ℝ} (a b : ℝ)
    (c : LinkCompetitor W₀ W₁ frame n row L U band back) : ℝ :=
  P2.rawOccurrenceCost h ω W₀ a c.leftOccurrence +
    ((walkCost ω c.path : ℝ) -
      h (toPlane (W₁.1.1 c.rightOccurrence) - toPlane (W₀.1.1 c.leftOccurrence))) +
    P2.rawOccurrenceCost h ω W₁ c.rightOccurrence b

/-- The raw link minimum over the physical link class; vertex-ended
competitors suffice. -/
def linkMinimum (h : Plane →L[ℝ] ℝ) (ω : Config) (W₀ W₁ : ParametrizedWalk)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n row L U band back a b : ℝ) : ℝ :=
  ⨅ c : LinkCompetitor W₀ W₁ frame n row L U band back, linkValue h ω a b c

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}
  (I : Run P p S)

/-! ### Windows, cuts and centers -/

/-- Half-width `8r` of a baseline meeting window, `r = s/1000` (the input tracking radius). -/
def cutRadius : ℝ := 8 * (slope I / 1000)

/-- Half-width `(1 + s) 8r` of a wall-height meeting window. -/
def heightRadius : ℝ := (1 + slope I) * cutRadius I

/-- The canonical meeting of a road `R` at transverse height `lift` (`0` for the primary,
`10 s` for the spare baseline) with wall `j` of world `w`. -/
def wallMeeting (o : Fin 2) (w : WorldKey) (T : Set Edge) (R : ParametrizedWalk) (lift : ℝ)
    (j : ℤ) (ω : I.Ω) : ℤ × ℤ :=
  meetPair R (wall I o w T j ω) ((j : ℝ) - cutRadius I) ((j : ℝ) + cutRadius I)
    ((j : ℝ) * slope I + lift - wallOffset I o w j ω - heightRadius I)
    ((j : ℝ) * slope I + lift - wallOffset I o w j ω + heightRadius I)

/-- The primary cut `c_i`: occurrence indices on the primary baseline and on primary
wall `i` of their canonical common vertex. -/
def cutPair (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℤ × ℤ :=
  wallMeeting I o primaryWorld (primaryRetained I o) (baselineRoad I o ω) 0 i ω

/-- The center occurrence of wall `j` of world `w` at absolute height `y`,
by the first-occurrence convention. -/
def center (o : Fin 2) (w : WorldKey) (T : Set Edge) (j : ℤ) (y : ℝ) (ω : I.Ω) : ℝ :=
  cutParameter (wall I o w T j ω) (y - wallOffset I o w j ω)

/-- The raw link minimum between walls `j, j+1` of world `w` at row `y`, band `s/50`,
drawdown `s/20`, in the environment `env` of that world. -/
def link (o : Fin 2) (w : WorldKey) (T : Set Edge) (env : Config) (j : ℤ) (y : ℝ)
    (ω : I.Ω) : ℝ :=
  linkMinimum I.f.h env (wall I o w T j ω) (wall I o w T (j + 1) ω)
    (slopedFrame (geometry I o)) (I.n : ℝ) y (j : ℝ) ((j + 1 : ℤ) : ℝ)
    (slope I / 50) (slope I / 20) (center I o w T j y ω) (center I o w T (j + 1) y ω)

/-- The midpoint row `(i + 1/2) s` of primary slot `i`. -/
def primaryRow (i : ℤ) : ℝ := ((i : ℝ) + 1 / 2) * slope I

/-! ### Gauges from the fixed label gauges -/

/-- The label of marked cut `k` of wall `j` in world `w`. -/
def wallLabel (o : Fin 2) (w : WorldKey) (j k : ℤ) : I.Λ := (w, wallCopy I o w j, k, 0)

/-- The label of marked cut `k` of the common spare baseline in comparison world `w`. -/
def spareLabel (o : Fin 2) (w : WorldKey) (k : ℤ) : I.Λ := (w, spareCopy I o, k, 0)

/-- The wall gauge `g_i` of the primary world at the cut `c_i`: the interpolated gauge
of primary wall `i` at the cut occurrence. It is shared
by the two neighboring slots. -/
def cutGauge (G : I.Λ → I.Ω → ℝ) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  P2.interpolatedGauge I.f.h (primaryEnvironment I o ω) (primaryWall I o i ω)
    (fun k => G (wallLabel I o primaryWorld i k) ω) ((cutPair I o i ω).2 : ℝ)

/-- The spare compatible gauge `H_s` at the spare marked cut `k`: the gauge of the
spare baseline's label in its own completion, computed from its common inputs only. -/
def spareGauge (G : I.Λ → I.Ω → ℝ) (o : Fin 2) (k : ℤ) (ω : I.Ω) : ℝ :=
  G (spareLabel I o spareBaselineWorld k) ω

/-! ### The primary slot -/

/-- Raw signed cost of the primary baseline from `c_i` to `c_{i+1}`. -/
def baselineCost (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  P2.rawOccurrenceCost I.f.h (primaryEnvironment I o ω) (baselineRoad I o ω)
    ((cutPair I o i ω).1 : ℝ) ((cutPair I o (i + 1) ω).1 : ℝ)

/-- **Field `baseline`.** `B_i`: the normalized corrected cost of the baseline subpath
from `c_i` to `c_{i+1}` in the endpoint convention `g_i, g_{i+1}`. -/
def baseline (G : I.Λ → I.Ω → ℝ) : Fin 2 → ℤ → I.Ω → ℝ := fun o i ω =>
  (baselineCost I o i ω - cutGauge I G o (i + 1) ω + cutGauge I G o i ω) / I.β

/-- The marked-cut gauges of primary wall `j`. -/
def wallGauges (G : I.Λ → I.Ω → ℝ) (o : Fin 2) (j : ℤ) (ω : I.Ω) : ℤ → ℝ :=
  fun k => G (wallLabel I o primaryWorld j k) ω

/-- The two corrected residual wall movements of slot `i`: wall `i` from the cut `c_i`
to the left center, wall `i+1` from the right center to `c_{i+1}`. -/
def residualArms (G : I.Λ → I.Ω → ℝ) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  correctedOccurrenceCost I.f.h (primaryEnvironment I o ω) (primaryWall I o i ω)
      (wallGauges I G o i ω) ((cutPair I o i ω).2 : ℝ)
      (center I o primaryWorld (primaryRetained I o) i (primaryRow I i) ω) +
    correctedOccurrenceCost I.f.h (primaryEnvironment I o ω) (primaryWall I o (i + 1) ω)
      (wallGauges I G o (i + 1) ω)
      (center I o primaryWorld (primaryRetained I o) (i + 1) (primaryRow I i) ω)
      ((cutPair I o (i + 1) ω).2 : ℝ)

/-- **Field `error`.** `E_i`: the normalized residual wall arms of slot `i`
(improvement:primary:eq1). It reads only primary walls `i, i+1`, the cuts and their
gauges; it does not read the link. -/
def error (G : I.Λ → I.Ω → ℝ) : Fin 2 → ℤ → I.Ω → ℝ :=
  fun o i ω => residualArms I G o i ω / I.β

/-! ### Forward transitions -/

/-- The spare marked-cut occurrence coordinate of nominal parameter `k`. -/
def spareCut (o : Fin 2) (k : ℤ) (ω : I.Ω) : ℝ := cutParameter (spareRoad I o ω) (k : ℝ)

/-- The 62 links of a transition chain from wall `k + 1` to wall `k + 63` of the
transition world `(o, side, i)` at the rows `row`, together with the 61 intervening
center-to-center wall movements. -/
def chainInterior (o side : Fin 2) (i k : ℤ) (row : ℤ → ℝ) (ω : I.Ω) : ℝ :=
  (∑ t : Fin 62, link I o (transitionWorld I o side i) (transitionRetained I o)
      (transitionEnvironment I o side i ω) (k + 1 + (t : ℕ)) (row (k + 1 + (t : ℕ))) ω) +
    ∑ t : Fin 61, P2.rawOccurrenceCost I.f.h (transitionEnvironment I o side i ω)
      (transitionWall I o side i (k + 2 + (t : ℕ)) ω)
      (center I o (transitionWorld I o side i) (transitionRetained I o) (k + 2 + (t : ℕ))
        (row (k + 1 + (t : ℕ))) ω)
      (center I o (transitionWorld I o side i) (transitionRetained I o) (k + 2 + (t : ℕ))
        (row (k + 2 + (t : ℕ))) ω)

/-- Meeting of the primary (`lift = 0`) or spare (`lift = 10 s`) baseline with wall `j`
of the transition world `(o, side, i)`. -/
def transitionMeeting (o side : Fin 2) (i : ℤ) (R : ParametrizedWalk) (lift : ℝ) (j : ℤ)
    (ω : I.Ω) : ℤ × ℤ :=
  wallMeeting I o (transitionWorld I o side i) (transitionRetained I o) R lift j ω

/-- Raw signed cost of the incoming transition `Γ_k^-`: primary baseline from `c_k` to
wall `k+1`, the 62-link chain at rows (improvement:transitions:eq1), wall `k+63` to the
spare baseline, spare baseline to its marked cut `k + 64`. -/
def incomingRaw (o : Fin 2) (k : ℤ) (ω : I.Ω) : ℝ :=
  let env := transitionEnvironment I o 0 k ω
  let row : ℤ → ℝ := fun j => incomingRow (slope I) k j
  let first := transitionMeeting I o 0 k (baselineRoad I o ω) 0 (k + 1) ω
  let last := transitionMeeting I o 0 k (spareRoad I o ω) (10 * slope I) (k + 63) ω
  P2.rawOccurrenceCost I.f.h env (baselineRoad I o ω) ((cutPair I o k ω).1 : ℝ) (first.1 : ℝ) +
    P2.rawOccurrenceCost I.f.h env (transitionWall I o 0 k (k + 1) ω) (first.2 : ℝ)
      (center I o (transitionWorld I o 0 k) (transitionRetained I o) (k + 1) (row (k + 1)) ω) +
    chainInterior I o 0 k k row ω +
    P2.rawOccurrenceCost I.f.h env (transitionWall I o 0 k (k + 63) ω)
      (center I o (transitionWorld I o 0 k) (transitionRetained I o) (k + 63) (row (k + 62)) ω)
      (last.2 : ℝ) +
    P2.rawOccurrenceCost I.f.h env (spareRoad I o ω) (last.1 : ℝ) (spareCut I o (k + 64) ω)

/-- Raw signed cost of the outgoing transition `Γ_j^+`, from the spare marked cut
`k = j - 63` to `c_{j+1}`, at the rows (improvement:transitions:eq2). -/
def outgoingRaw (o : Fin 2) (j : ℤ) (ω : I.Ω) : ℝ :=
  let k := j - 63
  let env := transitionEnvironment I o 1 j ω
  let row : ℤ → ℝ := fun l => outgoingRow (slope I) k l
  let first := transitionMeeting I o 1 j (spareRoad I o ω) (10 * slope I) (k + 1) ω
  let last := transitionMeeting I o 1 j (baselineRoad I o ω) 0 (k + 63) ω
  P2.rawOccurrenceCost I.f.h env (spareRoad I o ω) (spareCut I o k ω) (first.1 : ℝ) +
    P2.rawOccurrenceCost I.f.h env (transitionWall I o 1 j (k + 1) ω) (first.2 : ℝ)
      (center I o (transitionWorld I o 1 j) (transitionRetained I o) (k + 1) (row (k + 1)) ω) +
    chainInterior I o 1 j k row ω +
    P2.rawOccurrenceCost I.f.h env (transitionWall I o 1 j (k + 63) ω)
      (center I o (transitionWorld I o 1 j) (transitionRetained I o) (k + 63) (row (k + 62)) ω)
      (last.2 : ℝ) +
    P2.rawOccurrenceCost I.f.h env (baselineRoad I o ω) (last.1 : ℝ)
      ((cutPair I o (j + 1) ω).1 : ℝ)

/-- **Field `transition`.** `transition G o 0 i = C_i^-` (start gauge `g_i`, end gauge
`H_s` at spare cut `i + 64`) and `transition G o 1 i = C_i^+` (start gauge `H_s` at spare
cut `i - 63`, end gauge `g_{i+1}`), normalized by `β`. -/
def transition (G : I.Λ → I.Ω → ℝ) : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ := fun o side i ω =>
  if side = 0 then
    (incomingRaw I o i ω - spareGauge I G o (i + 64) ω + cutGauge I G o i ω) / I.β
  else
    (outgoingRaw I o i ω - cutGauge I G o (i + 1) ω + spareGauge I G o (i - 63) ω) / I.β

/-! ### The minimum `Z` of `Integrator.Data` is `min(B_i, L_i)` -/

end AhlbergHoffman.Strict.R415.Recipes.Primary
