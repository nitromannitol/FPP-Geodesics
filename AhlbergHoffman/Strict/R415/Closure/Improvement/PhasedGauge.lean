/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Links

/-! # Row-equivariant registration, references and gauge

New definitions, no theorem.

**Why new definitions.** `Gauges.registration` registers a label at its PHASE-FREE
nominal point and `Gauges.reference` picks a canonical wall cut by its phase-free index. A row
translation by `aB` moves the physical cut (the wall phase changes) but not those registrations,
so it does not permute the per-mesh gauge functions; the argument for exact
equality of row laws then does not apply. A rule commutes with translations only
if the nominal point is the one of the PHASED road, deterministic at every phase template. Here:
* `phasedNominalPoint`: the label's nominal point at its road's actual phase displacement;
* `phasedRegistration`: the nearest index to it in each offset mesh (same rounding as
  `Gauges.registration`);
* `phasedReference`: the canonical wall cut through the mesh column whose PHASED nominal height is
  nearest to the mesh row, so the distinguished label moves with its mesh;
* `phasedGauge`: the per-offset product-kernel formula of `Gauges.gauge` with these, and window
  radius `phasedRadius = 8(H+3)+20`: the comparison radius `H+3` is what
  `LocalComparison.localComparisonInputs` (radius `H` around the phase-free registration, at most
  one cell from the phased one) gives after telescoping through at most three reference labels.
For non-wall roads (baselines, access roads) the phase is zero and the phased registration is the
old one. The phased link family below is `Recipes/Links.lean` with `phasedGauge` in place of
`Gauges.gauge`; the crossing class `Links.Crossing` is unchanged.

`Fields.registration` and `Fields.reference` (Data.lean) remain the
deterministic old ones: the record's `LabelComparisons` is still produced by the
`LocalComparison` producer and is consumed only as an unused hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Improvement

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The nominal point of a label at its road's actual phase displacement
(deterministic at every fixed phase template). -/
def phasedNominalPoint (I : Run P p S) (l : I.Λ) (ω : I.Ω) : Plane :=
  toPlane (Gauges.displacement I l.2.1 ω + l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1))

/-- The per-offset registration at the phased nominal point: the lexicographically first nearest
index of the offset mesh `a`. -/
def phasedRegistration (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) (l : I.Λ) (ω : I.Ω) :
    ℤ × ℤ :=
  let x := Gauges.meshPoint I (labelWorld l) (phasedNominalPoint I l ω)
  (⌈x.1 - 1/2⌉, ⌈x.2 - Gauges.phaseFraction I a - 1/2⌉)

/-- The distinguished label of the offset mesh `a` at index `z`: the marked cut of the canonical
wall through column `z.1` whose PHASED nominal height is nearest to the mesh row `z.2 + a/m`
(the label `0` at `z + q_H`; it moves with
its mesh under row translations, with the integer carry of the wall phase). -/
def phasedReference (I : Run P p S) (w : WorldKey) (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ)
    (ω : I.Ω) : I.Λ :=
  let r := Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w)
  let y := Gauges.meshPoint I w (toPlane (Gauges.displacement I r ω))
  (w, r, ⌈(z.2 : ℝ) + Gauges.phaseFraction I a - y.2 - 1/2⌉, 0)

/-- The conditioning-window radius `8H' + 20` for the comparison radius `H' = H + 3`
(found:lem-finite-cell, `R = 8H + 20`). -/
def phasedRadius (I : Run P p S) : ℕ := 8 * (I.plan.H + 3) + 20

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The row-equivariant gauge.** Per offset mesh `a`, with phases held fixed as parameters:
`K_Φ(V_l) + K_{Q_R(z_a) ∪ Φ}(V_l − V_{ref}) − K_Φ(V_l − V_{ref})`, `z_a` the phased registration,
`ref` the phased reference at `z_a + q_H`, `q_H = (4R, 4R)`; then the average over `a`. The
window and the reference depend on the sample only through phase coordinates, which every kernel
keeps. -/
def phasedGauge (I : Run P p S) (l : I.Λ) : I.Ω → ℝ :=
  let V := Gauges.potential hPF hp hMoment hμ I
  let R := phasedRadius I
  let w := labelWorld l
  let Φ := Fields.phaseCoordinates (I := I)
  fun ω => (∑ a : Fin (I.plan.phaseSize : ℕ),
    let z := phasedRegistration I a l ω
    let Δ := fun ω' => V l ω' -
      V (phasedReference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ))) ω') ω'
    (Recipes.Access.signedKernel (I.Q F) Φ (V l) ω +
      Recipes.Access.signedKernel (I.Q F)
        ({i | Gauges.cell I w a i ∈ Fields.square R z} ∪ Φ) Δ ω -
      Recipes.Access.signedKernel (I.Q F) Φ Δ ω)) / (I.plan.phaseSize : ℝ)

/-! ### The phased link family (`Recipes/Links.lean` with `phasedGauge`) -/

/-- Gauge at a marked wall occurrence. -/
def phasedMarkedGauge (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω) (k : ℤ) : ℝ :=
  phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, k, 0) ω

/-- The interpolated wall gauge. -/
def phasedInterpolatedGauge (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω) (u : ℝ) : ℝ :=
  P2.interpolatedGauge I.f.h (Gauges.environment I w ω) (Links.wall I w j ω)
    (phasedMarkedGauge hPF hp hMoment hμ I w j ω) u

/-- The center-adjusted physical crossing cost, as `Links.cost` with the
phased center gauges. -/
def phasedCost (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c : Links.Crossing I w j row ω) : ℝ :=
  P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω) (Links.wall I w j ω)
      (Links.center I w j row ω) c.leftOccurrence +
    ((metricGraphWalkCost (Gauges.environment I w ω) c.path : ℝ) -
      I.f.h (walkPoint (Links.wall I w (j + 1) ω) c.rightOccurrence -
        walkPoint (Links.wall I w j ω) c.leftOccurrence)) +
    P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω) (Links.wall I w (j + 1) ω)
      c.rightOccurrence (Links.center I w (j + 1) row ω) +
    phasedInterpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω) -
    phasedInterpolatedGauge hPF hp hMoment hμ I w (j + 1) ω (Links.center I w (j + 1) row ω)

/-- The extended physical infimum over the crossing class. -/
def phasedInfimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) : EReal :=
  ⨅ c : Links.Crossing I w j row ω, (phasedCost hPF hp hMoment hμ I w j row ω c : EReal)

/-- The full column/row link field at row spacing `1/phaseSize`. -/
def phasedRowValue (I : Run P p S) (w : WorldKey) (j k : ℤ) (ω : I.Ω) : ℝ :=
  (phasedInfimum hPF hp hMoment hμ I w j ((k : ℝ) / (I.plan.phaseSize : ℝ)) ω).toReal

/-- The slot link at row `(i + 1/2) s` of the primary world of the type's orientation:
`Links.X` with the phased gauge. -/
def phasedX (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (i : ℤ) (ω : I.Ω) : ℝ :=
  (phasedInfimum hPF hp hMoment hμ I
    (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) i
    (((i : ℝ) + 1/2) * (I.plan.g.s : ℝ)) ω).toReal

/-- The normalized full row family of a link type (`Integrator.recipeRows` with the phased link
field): column `j`, row `k/m`, in the primary world of the type's orientation.
These are the extraction rows. -/
def phasedRecipeRows (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (j : ℕ) (k : ℤ) : I.Ω → ℝ :=
  fun ω => phasedRowValue hPF hp hMoment hμ I
    (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) j k ω / I.β

/-- **The statement `recipe_row_law`**: every phased
row has the law of the phased slot-0 link. A `Prop`, asserted nowhere here. -/
def PhasedRowLaw (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (j : ℕ) (k : ℤ) : Prop :=
  (I.Q F).map (phasedRecipeRows hPF hp hMoment hμ I a j k) =
    (I.Q F).map (fun ω => phasedX hPF hp hMoment hμ I a 0 ω / I.β)

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Improvement
