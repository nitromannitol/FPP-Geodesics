/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.Assembly
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.LinkMeasurability
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses2.WitnessFacts
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses3.Cascade
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Assembly
import Mathlib.Tactic

/-! # The extraction clause of the source runs

`h4Clause_of_extraction` gives the extraction clause of a run from one extraction record per
template on the good event `goodSet weights univ (cutAt I) (rowBadAt I)` of `fieldsAt`. Its inputs
for a source run: the phased rows are measurable and have the law of the slot-0 link
(`phasedRowLaw_of`, with the witness's phase mesh `phaseMesh_source`: the mesh resolves `s/2` and `s`
by the `rows` clause of `Side`, and `1/m ≤ s/1280000`), the cut event is measurable
(`measurableSet_cutAt`), the cut and row events have small probability (`cut_uniform_of`,
`phasedRowBad_le`), the column counts satisfy `ε·cols ≤ eN`, `cols ≤ CN` and `ε·cols ≤ CNν` (clauses
of the source scale, `ε` of orientation `0` by `OrderedNumeric`), and the records are the source
records of the templates (`Assembly`).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Extraction

section Source

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- **The phase mesh of a source run** resolves `s/2` and `s` (the `rows` clause of `Side`) and is
finer than `s/1000` (the witness's phase size is at least `1280000/s`). -/
theorem phaseMesh_source
    (hnum : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hinit : initialBounds hPF hp hMoment hμ I) :
    PhaseMeshCompatible I.plan.g.s ∅ I.plan.phaseSize := by
  have hgs : I.plan.g.s = I.request.s :=
    (hnum.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit)).geometry_s
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (I.plan.g.s : ℚ) * ((I.plan.phaseSize : ℕ) : ℚ) = 128 * q :=
    (hnum.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit)).rows
  have hstep : (1 : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) ≤ (I.request.s : ℝ) / 1280000 :=
    NumericClauses2.phaseStep_le I.request.hs
  have hs : (0 : ℝ) < (I.plan.g.s : ℝ) := by
    rw [hgs]; exact_mod_cast I.request.hs
  refine ⟨?_, ?_⟩
  · have h : (1 : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) < (I.plan.g.s : ℝ) / 1000 := by
      rw [hgs] at hs ⊢
      linarith
    have h' : (((1 : ℚ) / ((I.plan.phaseSize : ℕ) : ℚ) : ℚ) : ℝ) <
        ((I.plan.g.s / 1000 : ℚ) : ℝ) := by
      push_cast
      exact h
    exact Rat.cast_lt.mp h'
  · intro x hx
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨64 * q, by push_cast; linarith⟩
    · exact ⟨128 * q, by push_cast; linarith⟩

/-- **The common cut event is measurable**, from the measurability of the source cut events
(the hypothesis `hsrc`). -/
theorem measurableSet_cutAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hsrc : ∀ o, MeasurableSet (sourceCutEvent hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o)
      I o ((I.n : ℕ) ^ (I.plan.lengthPower + 5)) (fineAt hPF hp hMoment hμ I o).lam)) :
    MeasurableSet (cutAt hPF hp hMoment hμ I) := by
  unfold cutAt
  exact (((measurableSet_toMeasurable _ _).compl).inter (MeasurableSet.iInter hsrc)).inter
    (MeasurableSet.iInter fun a =>
      (measurable_templateEnv I a) (measurableSet_toMeasurable _ _).compl)

/-- **The extraction clause of a source run** from the row law, the measurable cut event, the cut
and row bounds and the records of the templates. -/
theorem h4Clause_source
    (hnum : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hinit : initialBounds hPF hp hMoment hμ I)
    (hlaw : ∀ a i k, Improvement.PhasedRowLaw hPF hp hMoment hμ I a i k)
    (hcut : MeasurableSet (cutAt hPF hp hMoment hμ I))
    (hcutp : I.Q F (cutAt hPF hp hMoment hμ I)ᶜ ≤ ENNReal.ofReal (1 / 8))
    (hrow : I.Q F (rowBadAt hPF hp hMoment hμ I) ≤ ENNReal.ofReal (1 / 4))
    (hext : ∀ ω ∈ cutAt hPF hp hMoment hμ I, ∀ a, ∃ E : Record,
      E.columns = columnsAt hPF hp hMoment hμ I a ∧
      E.Spec (fun j k => Improvement.phasedRecipeRows hPF hp hMoment hμ I a j k ω) I.plan.q
        (I.plan.e * I.N) (I.plan.a₀ * I.N) (fineAt hPF hp hMoment hμ I 0).δ
        (fineAt hPF hp hMoment hμ I 0).η 2 ∧
      I.plan.c * I.N ≤ (E.columns : ℝ) - E.omitted.card ∧
      ENNReal.ofReal (∑ i, (P7.tailCharge I.plan.T (E.tunnel i) +
        P7.tailCharge I.plan.T (E.cutError i))) ≤ (fieldsAt hPF hp hMoment hμ I).tail a ω) :
    H4Clause (F := F) I (fieldsAt hPF hp hMoment hμ I) := by
  have hM₀ : (1 : ℝ) ≤ I.plan.M₀ := NumericClauses3.plan_M₀_ge hPF hp hMoment hμ I.f I.request
  have hC : I.plan.C = 4 := NumericClauses3.plan_C hPF hp hMoment hμ I.f I.request
  have hcols : ∀ a, (fineAt hPF hp hMoment hμ I 0).ε * (columnsAt hPF hp hMoment hμ I a : ℝ) ≤
        I.plan.e * I.N ∧
      (columnsAt hPF hp hMoment hμ I a : ℝ) ≤ I.plan.C * I.N ∧
      (fineAt hPF hp hMoment hμ I 0).ε * (columnsAt hPF hp hMoment hμ I a : ℝ) ≤
        I.plan.C * I.N * I.plan.ν := by
    intro a
    have h11 := (hnum.2.2.2.2.2.2.2.2.2.2.1 I.f I.request (Links.templateOrientation I a)).2.2
    have hsc : sourceScale (F := F) I (Links.templateOrientation I a)
        (shapeAt hPF hp hMoment hμ I (Links.templateOrientation I a))
        (fineAt hPF hp hMoment hμ I (Links.templateOrientation I a)) :=
      hnum.2.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit) _
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s20, s21, s22, -⟩ := hsc
    rw [← h11]
    exact ⟨s20, s21, s22⟩
  refine h4Clause_of_extraction hPF I (fieldsAt hPF hp hMoment hμ I)
    (Improvement.phasedRecipeRows hPF hp hMoment hμ I)
    (fun a i k => PilotPorts.measurable_phasedRecipeRows hPF hp hMoment hμ I a i k)
    (fun a => PilotPorts.measurable_toReal_phasedInfimum hPF hp hMoment hμ I _ 0 _) hlaw
    Set.univ (cutAt hPF hp hMoment hμ I) hcut (columnsAt hPF hp hMoment hμ I)
    (δ := (fineAt hPF hp hMoment hμ I 0).δ) (η := (fineAt hPF hp hMoment hμ I 0).η)
    (ε := (fineAt hPF hp hMoment hμ I 0).ε) (d := 2) rfl (by simp) hcutp hrow
    (zero_le_one.trans hM₀) (by rw [hC]; norm_num) (fun a => (hcols a).1) (fun a => (hcols a).2.1)
    (fun a => (hcols a).2.2) ?_
  intro ω _ hω a
  obtain ⟨E, hE, hspec, hcount, htail⟩ := hext ω hω a
  exact ⟨E, hE, hspec, by rw [← hE]; exact hcount, htail⟩

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords
