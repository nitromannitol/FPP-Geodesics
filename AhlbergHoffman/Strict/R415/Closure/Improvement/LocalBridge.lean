/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Localized
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Transitions
public import AhlbergHoffman.Strict.R415.Closure.Obligations.Shared.G001
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.LocalMeasurable

/-! # The localized fields agree with the current ones almost surely

The first statement is the bridge that lets every estimate of `Primary.lean` and
`Transitions.lean` (stated for the current fields) serve the record's localized fields
(`Localized.lean`), which are exactly local. The second is the measurability of the localized fields,
as for the current fields.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Improvement

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The localized fields equal the current ones almost surely.** On the event where every
road copy tracks its nominal line (which has probability one: `AdmissibleRoad.tracking`, transferred
to the world by `World.measurePreserving_input`; proved
as `Recipes.Integrator.ae_road_tracking`), every edge read by a cost of slot `i`, of the link
`(w, j, row)`, of the transition `(o, side, i)` or of the spare period `i` lies in its box, so every
masked environment agrees with the world's environment there; the canonical meetings lie in their
windows. Hence, almost surely, for every slot and side, the localized slot minimum,
baseline, error, transition cost, spare period, cut gauge and slot links equal the current ones,
and so do the localized extraction rows (every row of every column: the same box argument for
the link at that row). -/
theorem ae_local_eq (S : Schedule μ) (I : Run P p S) (hI : Side I) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ (i : ℤ) (side : Fin 2),
      localPrimaryMinimum hPF hp hMoment hμ I o i ω = primaryMinimum hPF hp hMoment hμ I o i ω ∧
      localBaseline hPF hp hMoment hμ I o i ω = baseline hPF hp hMoment hμ I o i ω ∧
      localError hPF hp hMoment hμ I o i ω = error hPF hp hMoment hμ I o i ω ∧
      localTransition hPF hp hMoment hμ I o side i ω = transition hPF hp hMoment hμ I o side i ω ∧
      localSpare hPF hp hMoment hμ I o i ω = spare hPF hp hMoment hμ I o i ω ∧
      localCutGauge hPF hp hMoment hμ I o i ω = cutGauge hPF hp hMoment hμ I o i ω ∧
      (∀ a, localX hPF hp hMoment hμ I a i ω = phasedX hPF hp hMoment hμ I a i ω) ∧
      ∀ (a : Fin (I.plan.links : ℕ)) (j : ℕ) (k : ℤ),
        localRecipeRows hPF hp hMoment hμ I a j k ω = phasedRecipeRows hPF hp hMoment hμ I a j k ω := by
  exact Closure.localFields_eq_of_costGeometry hPF hp hMoment hμ
    @Closure.costPieceEdges_subset S I hI o

/-- **Measurability of the localized fields.**
The masked environment is a measurable function of the world (a coordinatewise selection), and
the rest of the measurability proof for the current fields applies with it; the localized slot links `localX` need the same
countable-code argument as the transition links. -/
theorem measurable_localFields (S : Schedule μ) (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (localBaseline hPF hp hMoment hμ I o i) ∧
      Measurable (localError hPF hp hMoment hμ I o i) ∧
      Measurable (localCutGauge hPF hp hMoment hμ I o i) ∧
      Measurable (localSpare hPF hp hMoment hμ I o i) ∧
      (∀ side, Measurable (localTransition hPF hp hMoment hμ I o side i)) ∧
      (∀ side j, Measurable (localTransitionLink hPF hp hMoment hμ I o side i j)) ∧
      ∀ a, Measurable (localX hPF hp hMoment hμ I a i) := by
  exact Proofs.PilotPrimary.measurable_localFields hPF hp hMoment hμ I o i

/-! ### Consequences of the almost sure equality -/

theorem ae_localPrimaryMinimum_eq (S : Schedule μ) (I : Run P p S) (hI : Side I) (o : Fin 2)
    (i : ℤ) :
    localPrimaryMinimum hPF hp hMoment hμ I o i =ᵐ[I.Q F] primaryMinimum hPF hp hMoment hμ I o i :=
  (ae_local_eq hPF hp hMoment hμ S I hI o).mono fun _ h => (h i 0).1

theorem ae_localBaseline_eq (S : Schedule μ) (I : Run P p S) (hI : Side I) (o : Fin 2) (i : ℤ) :
    localBaseline hPF hp hMoment hμ I o i =ᵐ[I.Q F] baseline hPF hp hMoment hμ I o i :=
  (ae_local_eq hPF hp hMoment hμ S I hI o).mono fun _ h => (h i 0).2.1

theorem ae_localError_eq (S : Schedule μ) (I : Run P p S) (hI : Side I) (o : Fin 2) (i : ℤ) :
    localError hPF hp hMoment hμ I o i =ᵐ[I.Q F] error hPF hp hMoment hμ I o i :=
  (ae_local_eq hPF hp hMoment hμ S I hI o).mono fun _ h => (h i 0).2.2.1

theorem ae_localTransition_eq (S : Schedule μ) (I : Run P p S) (hI : Side I) (o side : Fin 2)
    (i : ℤ) :
    localTransition hPF hp hMoment hμ I o side i =ᵐ[I.Q F] transition hPF hp hMoment hμ I o side i :=
  (ae_local_eq hPF hp hMoment hμ S I hI o).mono fun _ h => (h i side).2.2.2.1

theorem ae_localSpare_eq (S : Schedule μ) (I : Run P p S) (hI : Side I) (o : Fin 2) (i : ℤ) :
    localSpare hPF hp hMoment hμ I o i =ᵐ[I.Q F] spare hPF hp hMoment hμ I o i :=
  (ae_local_eq hPF hp hMoment hμ S I hI o).mono fun _ h => (h i 0).2.2.2.2.1

theorem ae_localX_eq (S : Schedule μ) (I : Run P p S) (hI : Side I)
    (a : Fin (I.plan.links : ℕ)) (i : ℤ) :
    localX hPF hp hMoment hμ I a i =ᵐ[I.Q F] phasedX hPF hp hMoment hμ I a i :=
  (ae_local_eq hPF hp hMoment hμ S I hI 0).mono fun _ h => (h i 0).2.2.2.2.2.2.1 a

end AhlbergHoffman.Strict.R415.Closure.Improvement
