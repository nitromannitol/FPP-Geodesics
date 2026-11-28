/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.LocalCarrier

/-! # The window inputs of the localized layer

New definitions, no theorem.

**Why.** The hypothesis of `localPiecesAgree` is agreement on the world tube of a window, which is
transversally bounded. The agreement lemmas behind the locality statements for the localized fields
assume agreement on full slab strips and conclude EQUALITY of whole walls; no slab strip lies in a
tube. The localized layer reads every wall only near its origin (centers, crossing windows, cuts and
meetings at clocks in `[−3, 3]`), every road only on a clock window, and every environment only on
deterministic boxes. So `localPiecesAgree` factors through the agreement of exactly these window
inputs:

* `WindowAgree R R' a b d`: two roads agree on the occurrence portion of the clock window `[a, b]`
  up to one index shift `d` (the fields of `WindowShift`). Occurrence numbers count from
  a road's origin, so a far change renumbers them; every localized quantity is invariant under a
  consistent renumbering (raw costs between occurrences, interpolated gauges indexed by clock
  periods, relative link codes, lattice walks).
* `WallInputsAgree`: a wall's window `[−3, 3]` around its origin (any shift), its height offset,
  and its marked gauges at the marks `−4, …, 4`.
* `PrimaryInputsAgree`, `TransitionInputsAgree`, `SpareInputsAgree`: the walls, boxes, baseline
  and spare windows and spare gauges read by the localized flags, tests and pieces of the slot
  window `[s₀, s₁]` (with the margins of the 64-wall transitions).

`tube_primaryInputs`, `tube_transitionInputs` and `tube_spareInputs` prove these from tube
agreement; the other statements of `LocalityParts.lean` are deterministic congruences under them.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Output

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- `R'` agrees with `R` on the occurrence portion of the clock window `[a, b]`, up to the index
shift `d`: the window ends move by `d`, and positions and clocks agree after the shift. -/
structure WindowAgree (R R' : ParametrizedWalk) (a b : ℝ) (d : ℤ) : Prop where
  left : cutParameter R' a = cutParameter R a + d
  right : P1.lastParameter R' b = P1.lastParameter R b + d
  pos : ∀ k : ℤ, ⌊cutParameter R a⌋ ≤ k → k ≤ ⌈P1.lastParameter R b⌉ → R'.1.1 (k + d) = R.1.1 k
  clock : ∀ u : ℝ, cutParameter R a ≤ u → u ≤ P1.lastParameter R b → R'.1.2 (u + d) = R.1.2 u

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The inputs of wall `j` of world `w` near its origin agree: its clock window `[−3, 3]` up to a
renumbering, its height offset, and its marked gauges at the marks `−4, …, 4`. The localized layer
reads walls only there (centers at clocks `row − θ_j ∈ [−2, 2]`, crossing windows `± s/25`, cuts
and meetings within the height radius). -/
structure WallInputsAgree (I : Run P p S) (w : WorldKey) (j : ℤ) (ω ω' : I.Ω) : Prop where
  wall : ∃ d : ℤ, WindowAgree (Links.wall I w j ω) (Links.wall I w j ω') (-3) 3 d
  height : Closure.Improvement.wallHeight I w j ω = Closure.Improvement.wallHeight I w j ω'
  gauge : ∀ k ∈ Icc (-4 : ℤ) 4,
    Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I w j ω k =
      Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I w j ω' k

/-- The primary-world inputs of the slot window `[s₀, s₁]`: the walls `s₀ − 2, …, s₁ + 3`, the
environment on their slot boxes (which contain the cut and primary link boxes), and the baseline on
the clock window `[s₀ − 3, s₁ + 3]` up to a renumbering. -/
structure PrimaryInputsAgree (I : Run P p S) (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ) : Prop where
  walls : ∀ j ∈ Icc (s₀ - 2) (s₁ + 3),
    WallInputsAgree hPF hp hMoment hμ I (Closure.Improvement.primaryKey o) j ω ω'
  env : ∀ i ∈ Icc (s₀ - 2) (s₁ + 3),
    ∀ e ∈ Closure.Improvement.slotBox I (Closure.Improvement.primaryKey o) i,
      Gauges.environment I (Closure.Improvement.primaryKey o) ω e =
        Gauges.environment I (Closure.Improvement.primaryKey o) ω' e
  baseline : ∃ d₀ : ℤ, WindowAgree (Closure.Improvement.baselineRoad I o ω)
    (Closure.Improvement.baselineRoad I o ω') ((s₀ : ℝ) - 3) ((s₁ : ℝ) + 3) d₀

/-- The transition-world inputs of the slot window `[s₀, s₁]`: in the joint world of every
transition `(side, i)` with `i ∈ [s₀ − 1, s₁ + 1]`, the walls `i − 70, …, i + 70` and the
environment on its transition box. -/
structure TransitionInputsAgree (I : Run P p S) (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ) : Prop where
  walls : ∀ side : Fin 2, ∀ i ∈ Icc (s₀ - 1) (s₁ + 1), ∀ j ∈ Icc (i - 70) (i + 70),
    WallInputsAgree hPF hp hMoment hμ I (Closure.Improvement.transitionKey I o side i) j ω ω'
  env : ∀ side : Fin 2, ∀ i ∈ Icc (s₀ - 1) (s₁ + 1),
    ∀ e ∈ Closure.Improvement.transitionBox I o side i,
      Gauges.environment I (Closure.Improvement.transitionKey I o side i) ω e =
        Gauges.environment I (Closure.Improvement.transitionKey I o side i) ω' e

/-- The spare inputs of the slot window `[s₀, s₁]`: the spare road on the clock window
`[s₀ − 70, s₁ + 70]` up to one renumbering, and the spare gauges there. -/
structure SpareInputsAgree (I : Run P p S) (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ) : Prop where
  road : ∃ d : ℤ, WindowAgree (Closure.Improvement.spareRoad I o ω)
    (Closure.Improvement.spareRoad I o ω') ((s₀ : ℝ) - 70) ((s₁ : ℝ) + 70) d
  gauge : ∀ k ∈ Icc (s₀ - 70) (s₁ + 70),
    Closure.Improvement.spareGauge hPF hp hMoment hμ I o k ω =
      Closure.Improvement.spareGauge hPF hp hMoment hμ I o k ω'

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Output
