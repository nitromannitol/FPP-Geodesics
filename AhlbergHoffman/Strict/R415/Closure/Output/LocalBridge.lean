/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.LocalCarrier
public import AhlbergHoffman.Strict.R415.Closure.Improvement.LocalBridge
public import AhlbergHoffman.Strict.R415.Closure.Obligations.Shared.G002
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.LocalSelection
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.LocalTests

/-! # The localized `carrier`: measurable selection and tests, and a.s. agreement

Statements about the localized `carrier`, and their consequences.

* `measurableSet_localSelectedCode` and `measurable_localTests` are the measurability of the
  localized selection and tests, versions of the measurability statements for the current
  `carrier`: exact measurability does not pass through null sets, so the record's localized
  `carrier` needs its own.
* `ae_localCarrier_eq` is the bridge for the output: almost surely the localized `carrier` IS the
  aligned `carrier` of `Carrier.lean`, for every cap and direction. With it, every almost-sure,
  integrability and a.e.-measurability statement proved for the aligned `carrier` serves the
  record's localized `carrier` (`Roads.lean`, `Accounting.lean`). Only the EXACT clauses
  (measurability of the rule and tube locality) are restated for the localized `carrier`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Output

open Integrator Recipes Recipes.Output Deterministic.Replacement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Measurable localized selection** (`measurableSet_localSelectedCode`; version of the
measurability of the selected code for the current fields).
For every link class, each value of the localized selected relative code is a measurable event:
the masked environment is a coordinatewise selection of the world, so the localized cost is
measurable on the eligible codes, and the first minimizer over the countable code space is
measurable. -/
theorem measurableSet_localSelectedCode (S : Schedule μ) (I : Run P p S) (w : WorldKey) (j : ℤ)
    (row : ℝ) (κ : Option RelCode) :
    MeasurableSet {ω | localSelectedCode hPF hp hMoment hμ I w j row ω = κ} := by
  exact Proofs.PilotPrimary.localSelectedCode_measurableSet hPF hp hMoment hμ I w j row κ

/-- **Measurable localized tests** (`measurable_localTests`). The localized
tests are the localized charge tests and the existence of the localized transition routes, a
countable union of measurable code events. Uses the measurability of the localized fields and of the
localized selection. -/
theorem measurable_localTests (S : Schedule μ) (I : Run P p S) (o : Fin 2) (j : ℤ) :
    Measurable (fun ω => localIncomingTest hPF hp hMoment hμ I o ω j) ∧
      Measurable (fun ω => localOutgoingTest hPF hp hMoment hμ I o ω j) := by
  exact Proofs.PilotPrimary.localTests_measurable hPF hp hMoment hμ I o j

/-- **The localized `carrier` is the aligned `carrier` almost surely** (`ae_localCarrier_eq`). On the
event where every road copy tracks its nominal line and the canonical meetings lie in their windows,
and the localized fields equal the current ones (`ae_local_eq`): for every used link every eligible
code has the same localized and current cost (the realizing crossing lies in its band and strip,
the wall arms and marked periods it reads lie in the link box), so the localized selection is the
current one; the two primary candidates lie in their slot box, so the masked tie-rule costs are
the full ones; the flags, tests and routes agree. The two `carrier`s are then the same construction
applied to equal inputs, for every cap `M` at once (the flags `M < Z_j` agree for all `M` when the
`Z_j` agree). -/
theorem ae_localCarrier_eq (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (R : ℕ) (hR : 64 ≤ R) :
    ∀ᵐ ω ∂I.Q F, ∀ (M : ℝ) (o : Fin 2),
      localCarrier hPF hp hMoment hμ R hR I M o ω = carrier hPF hp hMoment hμ R hR I M o ω := by
  exact Closure.localCarrier_eq_of_costGeometry hPF hp hMoment hμ
    @Closure.costPieceEdges_subset @Closure.Improvement.ae_local_eq S I hI R hR

/-! ### Consequences (wiring) -/

/-- Almost surely the localized output is the aligned output, for every cap and direction
(`ae_localCarrier_eq`; both outputs are the walks of their `carrier`s). -/
theorem ae_localOutput_eq (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (R : ℕ) (hR : 64 ≤ R) :
    ∀ᵐ ω ∂I.Q F, ∀ (M : ℝ) (o : Fin 2),
      localOutput hPF hp hMoment hμ R hR I M o ω = alignedOutput hPF hp hMoment hμ R hR I M o ω :=
  (ae_localCarrier_eq hPF hp hMoment hμ S I hI R hR).mono fun _ h M o =>
    congrArg BundledCarrier.walk (h M o)

/-- Almost surely the localized charge is the aligned charge, for every cap, direction and slot
(`ae_local_eq`: the charge is a pointwise function of the slot minima, transitions and spare
periods). -/
theorem ae_localCharge_eq (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (R : ℕ) :
    ∀ᵐ ω ∂I.Q F, ∀ (M : ℝ) (o : Fin 2) (j : ℤ),
      localCharge hPF hp hMoment hμ R I M o j ω = alignedCharge hPF hp hMoment hμ R I M o j ω := by
  have hZ : ∀ᵐ ω ∂I.Q F, ∀ (o : Fin 2) (i : ℤ),
      Closure.Improvement.localPrimaryMinimum hPF hp hMoment hμ I o i ω =
        Closure.Improvement.primaryMinimum hPF hp hMoment hμ I o i ω :=
    ae_all_iff.mpr fun o => ae_all_iff.mpr fun i =>
      Closure.Improvement.ae_localPrimaryMinimum_eq hPF hp hMoment hμ S I hI o i
  have hT : ∀ᵐ ω ∂I.Q F, ∀ (o side : Fin 2) (i : ℤ),
      Closure.Improvement.localTransition hPF hp hMoment hμ I o side i ω =
        Closure.Improvement.transition hPF hp hMoment hμ I o side i ω :=
    ae_all_iff.mpr fun o => ae_all_iff.mpr fun side => ae_all_iff.mpr fun i =>
      Closure.Improvement.ae_localTransition_eq hPF hp hMoment hμ S I hI o side i
  have hV : ∀ᵐ ω ∂I.Q F, ∀ (o : Fin 2) (i : ℤ),
      Closure.Improvement.localSpare hPF hp hMoment hμ I o i ω =
        Closure.Improvement.spare hPF hp hMoment hμ I o i ω :=
    ae_all_iff.mpr fun o => ae_all_iff.mpr fun i =>
      Closure.Improvement.ae_localSpare_eq hPF hp hMoment hμ S I hI o i
  filter_upwards [hZ, hT, hV] with ω eZ eT eV M o j
  simp only [localCharge, alignedCharge, Recipes.Output.charge, localZ, alignedZ, eZ o, eT o, eV o]

end AhlbergHoffman.Strict.R415.Closure.Output
