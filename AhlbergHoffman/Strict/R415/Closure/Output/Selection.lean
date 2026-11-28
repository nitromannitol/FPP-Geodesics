/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Realization
public import AhlbergHoffman.Strict.R415.Recipes.Output.Selection

/-! # The vertex-ended link selected in the relative order

New definitions, no theorem. The link is an attained minimum; for a loop-erased minimizer the
partial end edges are deleted and the wall attachments moved to the adjacent vertex occurrences,
and the first such vertex-ended minimizer is chosen in the relative order. Route types are
enumerated by a fixed order of their relative edge and occurrence codes; the relative order makes
the choice commute with translations.

**Why new definitions.** The existing output selects `Output.selectedLinkCode` over the
`LinkCompetitor` class on `Primary.wall` (not the class of `Links.X`), and orders codes
by the `Encodable` encoding of ABSOLUTE occurrences and vertices, which does not commute with
translation; the law may have atoms, so ties occur. Here a code is
RELATIVE: the two wall occurrences are offsets from the floors of the two center occurrences, and
the vertices are offsets from the left wall's vertex at the floor of its center. Eligibility is
membership of the realized walk in the integrator's crossing class `Links.Crossing` with the same
occurrences and segments, and the cost is that crossing's `phasedCost` (`Links.cost` with the
row-equivariant gauge of `PhasedGauge.lean`), so the selected link is compared with
`phasedInfimum`, the infimum defining the slot link `phasedX`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Output

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- A relative vertex code: left and right occurrence offsets and the relative vertex list. -/
abbrev RelCode := ℤ × ℤ × List (ℤ × ℤ)

/-- The left base occurrence: the floor of the left center. -/
def leftBase (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) : ℤ :=
  ⌊Links.center I w j row ω⌋

/-- The right base occurrence: the floor of the right center. -/
def rightBase (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) : ℤ :=
  ⌊Links.center I w (j + 1) row ω⌋

/-- The base vertex: the left wall's vertex at the left base occurrence. -/
def baseVertex (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) : ℤ × ℤ :=
  (Links.wall I w j ω).1.1 (leftBase I w j row ω)

/-- The absolute data `(a, b, vs)` of a relative code. -/
def absCode (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) (κ : RelCode) :
    ℤ × ℤ × List (ℤ × ℤ) :=
  (leftBase I w j row ω + κ.1, rightBase I w j row ω + κ.2.1,
    κ.2.2.map (· + baseVertex I w j row ω))

/-- The ordered segments of a lattice walk. -/
def walkSegments {x y : ℤ × ℤ} (q : grid.Walk x y) : List (Plane × Plane) :=
  q.darts.map fun d => (toPlane d.fst, toPlane d.snd)

/-- A vertex-ended crossing with absolute data `(a, b, vs)`: a lattice walk from the left wall's
occurrence `a` to the right wall's occurrence `b` with support `vs`, realized by a member of the
crossing class with the same wall occurrences and the same ordered segments. -/
def VertexCrossing (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) (a b : ℤ)
    (vs : List (ℤ × ℤ)) : Prop :=
  ∃ (q : grid.Walk ((Links.wall I w j ω).1.1 a) ((Links.wall I w (j + 1) ω).1.1 b))
    (c : Links.Crossing I w j row ω), q.support = vs ∧ c.leftOccurrence = a ∧
      c.rightOccurrence = b ∧ Links.segments c.path = walkSegments q

/-- Eligibility of a relative code. -/
def VertexEligible (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) (κ : RelCode) :
    Prop :=
  VertexCrossing I w j row ω (absCode I w j row ω κ).1 (absCode I w j row ω κ).2.1
    (absCode I w j row ω κ).2.2

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The center-corrected cost of an eligible relative code: `phasedCost` of a realizing crossing
(all realizing crossings have the same occurrences and segments). -/
def vertexCost (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) (κ : RelCode) : ℝ :=
  if h : VertexEligible I w j row ω κ then
    Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω h.choose_spec.choose else 0

/-- **The selected relative code**: the first minimizer of `vertexCost` over eligible relative
codes, in the fixed `Encodable` order of relative codes; `none` when no minimizer exists. -/
def selectedCode (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) : Option RelCode :=
  Recipes.Output.firstMinimum (VertexEligible I w j row ω)
    (vertexCost hPF hp hMoment hμ I w j row ω)

/-- **The selected vertex-ended link** in the form consumed by det8's total crossing and the
transition chains: its two wall occurrences and its lattice walk. -/
def selectedLink (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    Option ((ℤ × ℤ) × SIPath) :=
  (selectedCode hPF hp hMoment hμ I w j row ω).bind fun κ =>
    if h : VertexEligible I w j row ω κ then
      some (((absCode I w j row ω κ).1, (absCode I w j row ω κ).2.1), ⟨_, _, h.choose⟩)
    else none

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Output
