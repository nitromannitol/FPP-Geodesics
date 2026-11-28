/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.LocalCarrier
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.LocalFibers
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.LocalSelection
import AhlbergHoffman.Strict.R415.Recipes.Integrator.Measurability
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! # Measurability of the localized tests

This follows `Closure/Proofs/PilotOutput/Routes.lean`, for the localized output record. The localized selected link of every class is fibre-measurable: its code is
(see `LocalSelection.lean`), and its path is determined by the code's absolute data. The local
transition meetings are measurable integers (`LocalMeasurable.lean`). Transition chains, forward
arms and concatenations are then fibre-measurable by the calculus of `LocalFibers.lean`; so are the
localized routes of `Γ^±`. The arrivals and departures exist exactly when the route does and passes
three measurable endpoint tests. The charge tests are measurable (`measurable_localTransition`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Cuts and primary vertices (as in `PilotOutput/Routes.lean`) -/

theorem primaryCutOccurrence_eq_ite (R W : ParametrizedWalk) (t s off ε δ : ℝ) :
    Deterministic.Slots.primaryCutOccurrence R W t s off ε δ =
      if ∃ a b, P1.windowMeeting (t - ε) (t + ε) (t * s - off - δ) (t * s - off + δ) (R, W) a b
      then (Recipes.Primary.meetPair R W (t - ε) (t + ε) (t * s - off - δ) (t * s - off + δ)).1
      else ⌈cutParameter R t⌉ := by
  unfold Deterministic.Slots.primaryCutOccurrence Recipes.Primary.meetPair
  split_ifs <;> rfl

theorem measurable_primaryCutOccurrence {Ω : Type*} [MeasurableSpace Ω]
    {R W : Ω → ParametrizedWalk}
    (hR : Measurable R) (hW : Measurable W) (t s : ℝ) {off : Ω → ℝ} (hoff : Measurable off)
    (ε δ : ℝ) :
    Measurable (fun ω => Deterministic.Slots.primaryCutOccurrence (R ω) (W ω) t s (off ω) ε δ) := by
  have hc : Measurable (fun ω => t * s - off ω - δ) :=
    (measurable_const.sub hoff).sub measurable_const
  have hd : Measurable (fun ω => t * s - off ω + δ) :=
    (measurable_const.sub hoff).add measurable_const
  have hex : MeasurableSet {ω | ∃ a b, P1.windowMeeting (t - ε) (t + ε) (t * s - off ω - δ)
      (t * s - off ω + δ) (R ω, W ω) a b} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
      Recipes.Primary.measurableSet_windowMeeting' hR hW measurable_const measurable_const hc hd a b
  have hm := Recipes.Primary.measurable_meetPair hR hW (measurable_const (a := t - ε))
    (measurable_const (a := t + ε)) hc hd
  have hceil : Measurable (fun ω => ⌈cutParameter (R ω) t⌉) :=
    Measurable.comp (Int.measurable_ceil (R := ℝ))
      (P1.measurable_cutParameter.comp (hR.prodMk measurable_const))
  simp only [primaryCutOccurrence_eq_ite]
  exact Measurable.ite hex hm.fst hceil

theorem measurable_totalCut (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (Closure.Output.totalCut I o i) :=
  measurable_primaryCutOccurrence (measurable_baselineRoad I o) (measurable_wall I _ i) _ _
    (measurable_wallHeight I _ i) _ _

theorem measurable_cutVertex (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (Closure.Output.cutVertex I o i) :=
  Recipes.Primary.measurable_vertex (measurable_baselineRoad I o) (measurable_totalCut I o i)

theorem measurable_primaryVertex (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (fun ω => (Closure.Output.primaryVertex I o i ω).val) :=
  (measurable_of_countable (fun x : ℤ × ℤ => (Deterministic.Slots.boundedVertex
    (Recipes.Output.slotRegion I o i) (Recipes.Output.slotAnchor I o i) x).val)).comp
    (measurable_cutVertex I o i)

/-! ### Selected links -/

/-- The observable of a selected link: its occurrences, endpoints and support. -/
def linkData (x : (ℤ × ℤ) × SIPath) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × List (ℤ × ℤ) :=
  (x.1, pathData x.2)

theorem linkData_injective : Function.Injective linkData := by
  intro x y h
  simp only [linkData, Prod.mk.injEq] at h
  exact Prod.ext h.1 (pathData_injective h.2)

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem fiberMeasurable_localSelectedCode (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    FiberMeasurable (fun ω => Closure.Output.localSelectedCode hPF hp hMoment hμ I w j row ω) :=
  fun κ => localSelectedCode_measurableSet hPF hp hMoment hμ I w j row κ

theorem fiberMeasurable_localSelectedLink (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    FiberMeasurable (fun ω => Closure.Output.localSelectedLink hPF hp hMoment hμ I w j row ω) := by
  unfold Closure.Output.localSelectedLink
  refine (fiberMeasurable_localSelectedCode hPF hp hMoment hμ I w j row).bind fun κ => ?_
  have hA : Measurable fun ω => (Closure.Output.absCode I w j row ω κ).1 :=
    (measurable_of_countable (fun n : ℤ => n + κ.1)).comp (measurable_leftBase I w j row)
  have hB : Measurable fun ω => (Closure.Output.absCode I w j row ω κ).2.1 :=
    (measurable_of_countable (fun n : ℤ => n + κ.2.1)).comp (measurable_rightBase I w j row)
  have hL : FiberMeasurable fun ω => (Closure.Output.absCode I w j row ω κ).2.2 :=
    (FiberMeasurable.of_measurable (measurable_baseVertex I w j row)).comp
      (fun v => κ.2.2.map (· + v))
  refine FiberMeasurable.dite_some (measurableSet_vertexEligible I w j row κ) linkData
    linkData_injective
    (k := fun ω => (((Closure.Output.absCode I w j row ω κ).1,
        (Closure.Output.absCode I w j row ω κ).2.1),
      (Links.wall I w j ω).1.1 (Closure.Output.absCode I w j row ω κ).1,
      (Links.wall I w (j + 1) ω).1.1 (Closure.Output.absCode I w j row ω κ).2.1,
      (Closure.Output.absCode I w j row ω κ).2.2)) ?_ ?_
  · exact (FiberMeasurable.of_measurable (hA.prodMk hB)).prodMk
      ((FiberMeasurable.of_measurable
        (Recipes.Primary.measurable_vertex (measurable_wall I w j) hA)).prodMk
        ((FiberMeasurable.of_measurable
          (Recipes.Primary.measurable_vertex (measurable_wall I w (j + 1)) hB)).prodMk hL))
  · intro ω h
    simp only [linkData, pathData]
    rw [h.choose_spec.choose_spec.1]

/-! ### Localized transition chains and routes -/

theorem fiberMeasurable_localTLink (I : Run P p S) (o side : Fin 2) (i J : ℤ) (y : ℝ) :
    FiberMeasurable (fun ω => Closure.Output.localTLink hPF hp hMoment hμ I o side i J y ω) :=
  fiberMeasurable_localSelectedLink hPF hp hMoment hμ I _ J y

theorem fiberMeasurable_localTChain (I : Run P p S) (o side : Fin 2) (i k : ℤ) (row : ℤ → ℝ)
    (m : ℕ) :
    FiberMeasurable
      (fun ω => Closure.Output.localTChain hPF hp hMoment hμ I o side i k row ω m) := by
  induction m with
  | zero =>
    simp only [Closure.Output.localTChain]
    exact (fiberMeasurable_localTLink hPF hp hMoment hμ I o side i _ _).comp _
  | succ m ih =>
    simp only [Closure.Output.localTChain]
    refine ih.bind fun c => ?_
    refine (fiberMeasurable_localTLink hPF hp hMoment hμ I o side i _ _).bind fun l => ?_
    refine (fiberMeasurable_forwardSI (measurable_wall I _ _) measurable_const
      measurable_const).bind fun arm => ?_
    exact FiberMeasurable.const _

theorem fiberMeasurable_localIncomingRoute (I : Run P p S) (o : Fin 2) (i : ℤ) :
    FiberMeasurable (fun ω => Closure.Output.localIncomingRoute hPF hp hMoment hμ I o i ω) := by
  have hf := measurable_localTransitionMeeting I o 0 i (measurable_baselineRoad I o) 0 (i + 1)
  have hl := measurable_localTransitionMeeting I o 0 i (measurable_spareRoad I o)
    (10 * Recipes.Primary.slope I) (i + 63)
  unfold Closure.Output.localIncomingRoute
  refine (fiberMeasurable_localTChain hPF hp hMoment hμ I o 0 i i _ 61).bind fun c => ?_
  refine (fiberMeasurable_forwardSI (measurable_baselineRoad I o) (measurable_totalCut I o i)
    hf.fst).bind fun p₀ => ?_
  refine (fiberMeasurable_forwardSI (measurable_wall I _ _) hf.snd
    measurable_const).bind fun p₁ => ?_
  refine (fiberMeasurable_forwardSI (measurable_wall I _ _) measurable_const
    hl.snd).bind fun pₑ => ?_
  exact (FiberMeasurable.of_measurable hl.fst).comp
    (fun n => (Recipes.Output.chainSI p₀ [p₁, c.2.2, pₑ]).map fun r => (n, r))

theorem fiberMeasurable_localOutgoingRoute (I : Run P p S) (o : Fin 2) (j : ℤ) :
    FiberMeasurable (fun ω => Closure.Output.localOutgoingRoute hPF hp hMoment hμ I o j ω) := by
  have hf := measurable_localTransitionMeeting I o 1 j (measurable_spareRoad I o)
    (10 * Recipes.Primary.slope I) (j - 63 + 1)
  have hl := measurable_localTransitionMeeting I o 1 j (measurable_baselineRoad I o) 0
    (j - 63 + 63)
  unfold Closure.Output.localOutgoingRoute
  refine (fiberMeasurable_localTChain hPF hp hMoment hμ I o 1 j (j - 63) _ 61).bind fun c => ?_
  refine (fiberMeasurable_forwardSI (measurable_wall I _ _) hf.snd
    measurable_const).bind fun p₁ => ?_
  refine (fiberMeasurable_forwardSI (measurable_wall I _ _) measurable_const
    hl.snd).bind fun pₑ => ?_
  refine (fiberMeasurable_forwardSI (measurable_baselineRoad I o) hl.fst
    (measurable_totalCut I o (j + 1))).bind fun p_b => ?_
  exact (FiberMeasurable.of_measurable hf.fst).comp
    (fun n => (Recipes.Output.chainSI p₁ [c.2.2, pₑ, p_b]).map fun r => (n, r))

/-! ### Arrivals and departures through their routes -/

/-- The three endpoint tests of an incoming route. -/
def ArrivalOK (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) (q : ℤ × SIPath) : Prop :=
  q.2.start = (Closure.Output.primaryVertex I o k ω).val ∧
    q.2.finish = (Closure.Improvement.spareRoad I o ω).1.1 q.1 ∧
    (q.1 : ℝ) ≤ cutParameter (Closure.Improvement.spareRoad I o ω)
      ((k + Deterministic.Slots.transitionLength : ℤ) : ℝ)

/-- The three endpoint tests of an outgoing route. -/
def DepartureOK (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) (q : ℤ × SIPath) : Prop :=
  q.2.start = (Closure.Improvement.spareRoad I o ω).1.1 q.1 ∧
    q.2.finish = (Closure.Output.primaryVertex I o (j + 1) ω).val ∧
    cutParameter (Closure.Improvement.spareRoad I o ω)
      ((j + 1 - Deterministic.Slots.transitionLength : ℤ) : ℝ) ≤ (q.1 : ℝ)

theorem measurableSet_arrivalOK (I : Run P p S) (o : Fin 2) (k : ℤ) (q : ℤ × SIPath) :
    MeasurableSet {ω | ArrivalOK I o k ω q} := by
  have hS := measurable_spareRoad I o
  simp only [ArrivalOK, Set.ofPred_and]
  exact (measurableSet_eq_fun measurable_const (measurable_primaryVertex I o k)).inter
    ((measurableSet_eq_fun measurable_const
      (Recipes.Primary.measurable_vertex hS measurable_const)).inter
      (measurableSet_le measurable_const
        (P1.measurable_cutParameter.comp (hS.prodMk measurable_const))))

theorem measurableSet_departureOK (I : Run P p S) (o : Fin 2) (j : ℤ) (q : ℤ × SIPath) :
    MeasurableSet {ω | DepartureOK I o j ω q} := by
  have hS := measurable_spareRoad I o
  simp only [DepartureOK, Set.ofPred_and]
  exact (measurableSet_eq_fun measurable_const
      (Recipes.Primary.measurable_vertex hS measurable_const)).inter
    ((measurableSet_eq_fun measurable_const (measurable_primaryVertex I o (j + 1))).inter
      (measurableSet_le (P1.measurable_cutParameter.comp (hS.prodMk measurable_const))
        measurable_const))

theorem localIncomingArrival_eq (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) {q : ℤ × SIPath}
    (hq : Closure.Output.localIncomingRoute hPF hp hMoment hμ I o k ω = some q)
    (hok : ArrivalOK I o k ω q) :
    Closure.Output.localIncomingArrival hPF hp hMoment hμ I o k ω =
      some ⟨q.1, q.2.walk.copy hok.1 hok.2.1, hok.2.2⟩ := by
  unfold Closure.Output.localIncomingArrival
  rw [hq, Option.bind_some]
  exact dite_eq_left hok

theorem localIncomingArrival_isSome_iff (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) :
    (Closure.Output.localIncomingArrival hPF hp hMoment hμ I o k ω).isSome ↔
      ∃ q, Closure.Output.localIncomingRoute hPF hp hMoment hμ I o k ω = some q ∧
        ArrivalOK I o k ω q := by
  constructor
  · intro h
    unfold Closure.Output.localIncomingArrival at h
    cases hq : Closure.Output.localIncomingRoute hPF hp hMoment hμ I o k ω with
    | none => simp [hq] at h
    | some q =>
      rw [hq, Option.bind_some] at h
      split_ifs at h with hok
      · exact ⟨q, rfl, hok⟩
      · simp at h
  · rintro ⟨q, hq, hok⟩
    rw [localIncomingArrival_eq hPF hp hMoment hμ I o k ω hq hok]
    rfl

theorem localOutgoingDeparture_eq (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) {q : ℤ × SIPath}
    (hq : Closure.Output.localOutgoingRoute hPF hp hMoment hμ I o j ω = some q)
    (hok : DepartureOK I o j ω q) :
    Closure.Output.localOutgoingDeparture hPF hp hMoment hμ I o j ω =
      some ⟨q.1, q.2.walk.copy hok.1 hok.2.1, hok.2.2⟩ := by
  unfold Closure.Output.localOutgoingDeparture
  rw [hq, Option.bind_some]
  exact dite_eq_left hok

theorem localOutgoingDeparture_isSome_iff (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) :
    (Closure.Output.localOutgoingDeparture hPF hp hMoment hμ I o j ω).isSome ↔
      ∃ q, Closure.Output.localOutgoingRoute hPF hp hMoment hμ I o j ω = some q ∧
        DepartureOK I o j ω q := by
  constructor
  · intro h
    unfold Closure.Output.localOutgoingDeparture at h
    cases hq : Closure.Output.localOutgoingRoute hPF hp hMoment hμ I o j ω with
    | none => simp [hq] at h
    | some q =>
      rw [hq, Option.bind_some] at h
      split_ifs at h with hok
      · exact ⟨q, rfl, hok⟩
      · simp at h
  · rintro ⟨q, hq, hok⟩
    rw [localOutgoingDeparture_eq hPF hp hMoment hμ I o j ω hq hok]
    rfl

theorem measurableSet_localIncomingArrival_isSome (I : Run P p S) (o : Fin 2) (k : ℤ) :
    MeasurableSet
      {ω | (Closure.Output.localIncomingArrival hPF hp hMoment hμ I o k ω).isSome} := by
  simp only [localIncomingArrival_isSome_iff]
  refine (fiberMeasurable_localIncomingRoute hPF hp hMoment hμ I o k).measurableSet_select
    (C := fun x ω => ∃ q, x = some q ∧ ArrivalOK I o k ω q) fun x => ?_
  cases x with
  | none => simp
  | some q =>
    simp only [Option.some.injEq, exists_eq_left']
    exact measurableSet_arrivalOK I o k q

theorem measurableSet_localOutgoingDeparture_isSome (I : Run P p S) (o : Fin 2) (j : ℤ) :
    MeasurableSet
      {ω | (Closure.Output.localOutgoingDeparture hPF hp hMoment hμ I o j ω).isSome} := by
  simp only [localOutgoingDeparture_isSome_iff]
  refine (fiberMeasurable_localOutgoingRoute hPF hp hMoment hμ I o j).measurableSet_select
    (C := fun x ω => ∃ q, x = some q ∧ DepartureOK I o j ω q) fun x => ?_
  cases x with
  | none => simp
  | some q =>
    simp only [Option.some.injEq, exists_eq_left']
    exact measurableSet_departureOK I o j q

/-- **The localized tests are measurable.** -/
theorem localTests_measurable (I : Run P p S) (o : Fin 2) (j : ℤ) :
    Measurable (fun ω => Closure.Output.localIncomingTest hPF hp hMoment hμ I o ω j) ∧
      Measurable (fun ω => Closure.Output.localOutgoingTest hPF hp hMoment hμ I o ω j) := by
  have ht (side : Fin 2) := measurable_localTransition hPF hp hMoment hμ I o side j
  refine ⟨measurableSet_setOfPred.mp ?_, measurableSet_setOfPred.mp ?_⟩
  · simp only [Closure.Output.localIncomingTest, Set.ofPred_and]
    exact (measurableSet_le (continuous_abs.measurable.comp (ht 0)) measurable_const).inter
      (measurableSet_localIncomingArrival_isSome hPF hp hMoment hμ I o j)
  · simp only [Closure.Output.localOutgoingTest, Set.ofPred_and]
    exact (measurableSet_le (continuous_abs.measurable.comp (ht 1)) measurable_const).inter
      (measurableSet_localOutgoingDeparture_isSome hPF hp hMoment hμ I o j)

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
