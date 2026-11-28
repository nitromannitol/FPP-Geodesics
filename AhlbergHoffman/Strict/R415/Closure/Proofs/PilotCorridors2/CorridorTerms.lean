/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.ExteriorParts
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessNear
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.CorridorMeets
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.Floor

/-! # The raw corridor terms are integrable

* Segment terms (`segA`, `segB`): the raw cost of a corridor between two consecutive meetings and
  its gauges at the meetings; turn terms: the two corridor gauges at a meeting. These are
  integrable because the meeting clocks are a.s. bounded (`CorridorMeets`).
* Entry and exit terms: the exterior detour value between a portal and a clock-distance exterior
  vertex, with the corridor gauge at the portal and the test road's gauge at the exterior vertex.
  On the tracking event the portal and the exterior vertex lie in fixed finite boxes, and the
  exterior clock is bounded (`ExteriorParts`). So the gauges are integrable and the detour value
  is dominated by finitely many fixed exterior walks (`integrable_detour`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2

open Integrator Recipes Recipes.Access Closure.Proofs.PilotAccess Closure.Proofs.PilotCorridors

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

section Terms

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem measurable_meetA_real (I : Run P p S) (o : Fin 2) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (k l : ℤ) :
    Measurable (fun ω => ((corridorMeet I o Sp v π k l ω).1 : ℝ)) :=
  (measurable_of_countable (fun i : ℤ => (i : ℝ))).comp
    (measurable_fst.comp (measurable_corridorMeet I o Sp v π k l))

theorem measurable_meetB_real (I : Run P p S) (o : Fin 2) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (k l : ℤ) :
    Measurable (fun ω => ((corridorMeet I o Sp v π k l ω).2 : ℝ)) :=
  (measurable_of_countable (fun i : ℤ => (i : ℝ))).comp
    (measurable_snd.comp (measurable_corridorMeet I o Sp v π k l))

/-- The `A`-corridor gauge at a meeting is integrable. -/
theorem integrable_gA (I : Run P p S) (hfine : Fine I) (o : Fin 2) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (k l : ℤ) :
    Integrable (fun ω => (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).gA k
      (withPhases I π ω)
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π ω)))
      (I.Q F) := by
  obtain ⟨M, hM⟩ := ae_clock_meetA_le hPF I hfine o Sp v π k l
  exact integrable_gauge_template hPF hp hMoment hμ I o π _ (measurable_meetA_real I o Sp v π k l)
    M hM

/-- The `B`-corridor gauge at a meeting is integrable. -/
theorem integrable_gB (I : Run P p S) (hfine : Fine I) (o : Fin 2) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (k l : ℤ) :
    Integrable (fun ω => (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).gB l
      (withPhases I π ω)
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB k l (withPhases I π ω)))
      (I.Q F) := by
  obtain ⟨M, hM⟩ := ae_clock_meetB_le hPF I hfine o Sp v π k l
  exact integrable_gauge_template hPF hp hMoment hμ I o π _ (measurable_meetB_real I o Sp v π k l)
    M hM

/-- **The corridor road terms: every segment and turn term is integrable.** The entry and exit terms
attach to the source h-face exterior and are treated separately. -/
theorem integrable_rawTerm (I : Run P p S)
    (hfine : Fine I) (o : Fin 2)
    (D : AccessDesign) (ty : TestType) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (e : CorridorTerm)
    (he : ∀ w, e ≠ CorridorTerm.entry w ∧ e ≠ CorridorTerm.exit w) :
    Integrable (RealizedAccess.rawTerm hPF hp hMoment hμ D I o ty Sp v π e) (I.Q F) := by
  cases e with
  | segA k l =>
    obtain ⟨M1, hM1⟩ := ae_clock_meetA_le hPF I hfine o Sp v π k l
    obtain ⟨M2, hM2⟩ := ae_clock_meetA_le hPF I hfine o Sp v π k (l + 1)
    have hb1 := hM1.mono fun ω h => h.trans (show (M1 : ℝ) ≤ (max M1 M2 : ℕ) by
      exact_mod_cast le_max_left M1 M2)
    have hb2 := hM2.mono fun ω h => h.trans (show (M2 : ℝ) ≤ (max M1 M2 : ℕ) by
      exact_mod_cast le_max_right M1 M2)
    have iR := integrable_rawCost_template hPF I o π _ (measurable_meetA_real I o Sp v π k l)
      (measurable_meetA_real I o Sp v π k (l + 1)) _ hb1 hb2
    have iG1 := integrable_gA hPF hp hMoment hμ I hfine o Sp v π k (l + 1)
    have iG0 := integrable_gA hPF hp hMoment hμ I hfine o Sp v π k l
    refine (((iR.sub iG1).add iG0).div_const I.β).congr (Filter.Eventually.of_forall fun ω => ?_)
    rfl
  | segB l k =>
    obtain ⟨M1, hM1⟩ := ae_clock_meetB_le hPF I hfine o Sp v π k l
    obtain ⟨M2, hM2⟩ := ae_clock_meetB_le hPF I hfine o Sp v π (k + 1) l
    have hb1 := hM1.mono fun ω h => h.trans (show (M1 : ℝ) ≤ (max M1 M2 : ℕ) by
      exact_mod_cast le_max_left M1 M2)
    have hb2 := hM2.mono fun ω h => h.trans (show (M2 : ℝ) ≤ (max M1 M2 : ℕ) by
      exact_mod_cast le_max_right M1 M2)
    have iR := integrable_rawCost_template hPF I o π _ (measurable_meetB_real I o Sp v π k l)
      (measurable_meetB_real I o Sp v π (k + 1) l) _ hb1 hb2
    have iG1 := integrable_gB hPF hp hMoment hμ I hfine o Sp v π (k + 1) l
    have iG0 := integrable_gB hPF hp hMoment hμ I hfine o Sp v π k l
    refine (((iR.sub iG1).add iG0).div_const I.β).congr (Filter.Eventually.of_forall fun ω => ?_)
    rfl
  | turn k l =>
    have iGA := integrable_gA hPF hp hMoment hμ I hfine o Sp v π k l
    have iGB := integrable_gB hPF hp hMoment hμ I hfine o Sp v π k l
    refine ((iGA.sub iGB).div_const I.β).congr (Filter.Eventually.of_forall fun ω => ?_)
    rfl
  | entry w => exact absurd rfl (he w).1
  | exit w => exact absurd rfl (he w).2

end Terms

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2
