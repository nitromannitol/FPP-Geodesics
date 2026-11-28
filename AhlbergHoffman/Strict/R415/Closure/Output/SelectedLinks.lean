/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.Selection
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Transitions
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.SelectedCode
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.SelectedShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.VertexLinks

/-! # The selected vertex-ended links

For the aligned recipes the slot link of `Fields.Z` IS `Links.X`, so the a.e. agreement of the
slot link is definitional.
What remains is the physical junction: the output's selected crossing must
attain the infimum defining `Links.X` with vertex endpoints, measurably, and covariantly under
translation, for every primary slot and every transition link. Ties are resolved in the relative
order of `Closure.Output.selectedCode`; no uniqueness of minimizers is assumed (the law may have
atoms).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Output

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Vertex-ended attainment** (`ae_vertexLinks`). Almost surely, for every
used link, the relative selection returns a code, and its center-corrected cost is the infimum
defining `Links.X` (resp. the transition link): attainment on the nonempty class, loop erasure,
deletion of the partial end edges with the attachments moved to the adjacent wall vertices (the
change is `0` or `−2τ ≤ 0`, by nonnegative weights), the band, strip and all-pairs drawdown surviving the deletion, and
the nominal windows (wider than band plus tracking error) retaining the reduced crossing.
Uses the nonempty crossing classes, `LinkCoding.exists_minimum` and loop erasure
(Attainment.lean). -/
theorem ae_vertexLinks (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I) :
    ∀ᵐ ω ∂I.Q F, ∀ w j row, Closure.Improvement.UsedLink I w j row →
      ∃ κ, selectedCode hPF hp hMoment hμ I w j row ω = some κ ∧
        vertexCost hPF hp hMoment hμ I w j row ω κ =
          (Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω).toReal := by
  exact Proofs.PilotOutput.vertexLinks_ae hPF hp hMoment hμ
    (Closure.Improvement.ae_nonempty_crossings hPF) I hI

/-- **Measurable selection** (`measurableSet_selectedCode`). For every link class (any world, wall
and row), each value of the selected relative code is a measurable event: eligibility is a countable
family of closed conditions on measurable road records and the cost is measurable on it; the first
minimizer over the countable code space is then measurable.
Uses the proved `LinkCoding.measurable_constraint`, `measurable_center`. -/
theorem measurableSet_selectedCode (S : Schedule μ) (I : Run P p S) (w : WorldKey) (j : ℤ)
    (row : ℝ) (κ : Option RelCode) :
    MeasurableSet {ω | selectedCode hPF hp hMoment hμ I w j row ω = κ} := by
  exact Proofs.PilotOutput.selectedCode_measurableSet hPF hp hMoment hμ I w j row κ

/-- **Covariance of the relative selection under the slot shift** (`ae_selectedCode_covariant`).
Almost surely, the selected relative code of primary slot `i` at the shifted world is that of slot
`i + k`, and the selected code of every transition link is that of the translated transition: the
walls, their centers and costs are covariant, and relative codes are invariant under the
translation (the relative order makes the choice commute with translations). Uses the wall
covariance of the slot shift. -/
theorem ae_selectedCode_covariant (S : Schedule μ) (I : Run P p S)
    (_hI : Closure.Improvement.Side I) (o : Fin 2) (k : ℤ) :
    ∀ᵐ ω ∂I.Q F,
      (∀ i : ℤ, selectedCode hPF hp hMoment hμ I (Closure.Improvement.primaryKey o) i
          (Recipes.Primary.primaryRow I i) (Recipes.Output.slotShift I o k ω) =
        selectedCode hPF hp hMoment hμ I (Closure.Improvement.primaryKey o) (i + k)
          (Recipes.Primary.primaryRow I (i + k)) ω) ∧
      ∀ (side : Fin 2) (i J : ℤ) (y : ℝ),
        selectedCode hPF hp hMoment hμ I (Closure.Improvement.transitionKey I o side i) J y
            (Recipes.Output.slotShift I o k ω) =
          selectedCode hPF hp hMoment hμ I (Closure.Improvement.transitionKey I o side (i + k))
            (J + k) y ω := by
  exact Proofs.PilotOutput.selectedCode_covariant hPF hp hMoment hμ I o k

end AhlbergHoffman.Strict.R415.Closure.Output
