/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.Carrier
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.Fibers
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.SelectedCode
import AhlbergHoffman.Strict.R415.Recipes.Integrator.Measurability
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! # Measurability of the aligned cuts, links and transition routes

The aligned cut occurrences and meetings are measurable integers (`Recipes.Primary.meetPair`
through the canonical window pair, with the phase-selected wall heights). The selected
vertex-ended link of every class is fibre-measurable: its code is (`SelectedCode.lean`),
and its path is determined by the code's absolute data. Transition chains, forward arms and
concatenations are then fibre-measurable by the calculus of `Fibers.lean`; so are the routes of
`Γ^±`. The arrivals and departures are read through their routes: they exist exactly when the
route does and passes three measurable endpoint tests, and their occurrence, length and vertices
are those of the route.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Roads, heights, meetings and cuts -/

theorem measurable_wall (I : Run P p S) (w : WorldKey) (j : ℤ) :
    Measurable (Links.wall I w j) :=
  Recipes.Integrator.measurable_road I w _

theorem measurable_baselineRoad (I : Run P p S) (o : Fin 2) :
    Measurable (Closure.Improvement.baselineRoad I o) :=
  Recipes.Integrator.measurable_road I _ _

theorem measurable_spareRoad (I : Run P p S) (o : Fin 2) :
    Measurable (Closure.Improvement.spareRoad I o) :=
  Recipes.Integrator.measurable_road I _ _

theorem measurable_wallHeight (I : Run P p S) (w : WorldKey) (j : ℤ) :
    Measurable (Closure.Improvement.wallHeight I w j) :=
  (measurable_of_countable (fun d : ℤ × ℤ => (Links.coordinates I w (toPlane d)).2)).comp
    ((measurable_of_countable (fun b : Fin (I.plan.phaseSize : ℕ) =>
      Gauges.nominalOrigin I (Gauges.wallCopy I w j) +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I (Gauges.wallCopy I w j))) b)).comp
      (Gauges.measurable_phase I _))

theorem measurable_wallMeeting (I : Run P p S) (w : WorldKey) {R : I.Ω → ParametrizedWalk}
    (hR : Measurable R) (t₀ h₀ : ℝ) (j : ℤ) :
    Measurable (fun ω => Closure.Improvement.wallMeeting I w (R ω) t₀ h₀ j ω) :=
  Recipes.Primary.measurable_meetPair hR (measurable_wall I w j) measurable_const measurable_const
    ((measurable_const.sub (measurable_wallHeight I w j)).sub measurable_const)
    ((measurable_const.sub (measurable_wallHeight I w j)).add measurable_const)

theorem measurable_transitionMeeting (I : Run P p S) (o side : Fin 2) (i : ℤ)
    {R : I.Ω → ParametrizedWalk} (hR : Measurable R) (lift : ℝ) (j : ℤ) :
    Measurable (fun ω => Closure.Improvement.transitionMeeting I o side i (R ω) lift j ω) :=
  measurable_wallMeeting I _ hR _ _ j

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
  have hc : Measurable (fun ω => t * s - off ω - δ) := (measurable_const.sub hoff).sub measurable_const
  have hd : Measurable (fun ω => t * s - off ω + δ) := (measurable_const.sub hoff).add measurable_const
  have hex : MeasurableSet {ω | ∃ a b, P1.windowMeeting (t - ε) (t + ε) (t * s - off ω - δ)
      (t * s - off ω + δ) (R ω, W ω) a b} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
      Recipes.Primary.measurableSet_windowMeeting' hR hW measurable_const measurable_const hc hd a b
  have hm := Recipes.Primary.measurable_meetPair hR hW (measurable_const (a := t - ε))
    (measurable_const (a := t + ε)) hc hd
  have hceil : Measurable (fun ω => ⌈cutParameter (R ω) t⌉) :=
    Int.measurable_ceil.comp (P1.measurable_cutParameter.comp (hR.prodMk measurable_const))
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

theorem fiberMeasurable_selectedCode (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    FiberMeasurable (fun ω => Closure.Output.selectedCode hPF hp hMoment hμ I w j row ω) :=
  fun κ => selectedCode_measurableSet hPF hp hMoment hμ I w j row κ

theorem fiberMeasurable_selectedLink (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    FiberMeasurable (fun ω => Closure.Output.selectedLink hPF hp hMoment hμ I w j row ω) := by
  unfold Closure.Output.selectedLink
  refine (fiberMeasurable_selectedCode hPF hp hMoment hμ I w j row).bind fun κ => ?_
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

/-! ### Transition chains and routes -/

theorem measurable_transitionWall (I : Run P p S) (o side : Fin 2) (i j : ℤ) :
    Measurable (Closure.Improvement.transitionWall I o side i j) :=
  measurable_wall I _ j

theorem fiberMeasurable_tLink (I : Run P p S) (o side : Fin 2) (i J : ℤ) (y : ℝ) :
    FiberMeasurable (fun ω => Closure.Output.tLink hPF hp hMoment hμ I o side i J y ω) :=
  fiberMeasurable_selectedLink hPF hp hMoment hμ I _ J y

theorem fiberMeasurable_tChain (I : Run P p S) (o side : Fin 2) (i k : ℤ) (row : ℤ → ℝ)
    (m : ℕ) :
    FiberMeasurable (fun ω => Closure.Output.tChain hPF hp hMoment hμ I o side i k row ω m) := by
  induction m with
  | zero =>
    simp only [Closure.Output.tChain]
    exact (fiberMeasurable_tLink hPF hp hMoment hμ I o side i _ _).comp _
  | succ m ih =>
    simp only [Closure.Output.tChain]
    refine ih.bind fun c => ?_
    refine (fiberMeasurable_tLink hPF hp hMoment hμ I o side i _ _).bind fun l => ?_
    refine (fiberMeasurable_forwardSI (measurable_transitionWall I o side i _) measurable_const
      measurable_const).bind fun arm => ?_
    exact FiberMeasurable.const _

theorem fiberMeasurable_incomingRoute (I : Run P p S) (o : Fin 2) (i : ℤ) :
    FiberMeasurable (fun ω => Closure.Output.incomingRoute hPF hp hMoment hμ I o i ω) := by
  have hf := measurable_transitionMeeting I o 0 i (measurable_baselineRoad I o) 0 (i + 1)
  have hl := measurable_transitionMeeting I o 0 i (measurable_spareRoad I o)
    (10 * Recipes.Primary.slope I) (i + 63)
  unfold Closure.Output.incomingRoute
  refine (fiberMeasurable_tChain hPF hp hMoment hμ I o 0 i i _ 61).bind fun c => ?_
  refine (fiberMeasurable_forwardSI (measurable_baselineRoad I o) (measurable_totalCut I o i)
    hf.fst).bind fun p₀ => ?_
  refine (fiberMeasurable_forwardSI (measurable_transitionWall I o 0 i _) hf.snd
    measurable_const).bind fun p₁ => ?_
  refine (fiberMeasurable_forwardSI (measurable_transitionWall I o 0 i _) measurable_const
    hl.snd).bind fun pₑ => ?_
  exact (FiberMeasurable.of_measurable hl.fst).comp
    (fun n => (Recipes.Output.chainSI p₀ [p₁, c.2.2, pₑ]).map fun r => (n, r))

theorem fiberMeasurable_outgoingRoute (I : Run P p S) (o : Fin 2) (j : ℤ) :
    FiberMeasurable (fun ω => Closure.Output.outgoingRoute hPF hp hMoment hμ I o j ω) := by
  have hf := measurable_transitionMeeting I o 1 j (measurable_spareRoad I o)
    (10 * Recipes.Primary.slope I) (j - 63 + 1)
  have hl := measurable_transitionMeeting I o 1 j (measurable_baselineRoad I o) 0 (j - 63 + 63)
  unfold Closure.Output.outgoingRoute
  refine (fiberMeasurable_tChain hPF hp hMoment hμ I o 1 j (j - 63) _ 61).bind fun c => ?_
  refine (fiberMeasurable_forwardSI (measurable_transitionWall I o 1 j _) hf.snd
    measurable_const).bind fun p₁ => ?_
  refine (fiberMeasurable_forwardSI (measurable_transitionWall I o 1 j _) measurable_const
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

theorem incomingArrival_eq (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) {q : ℤ × SIPath}
    (hq : Closure.Output.incomingRoute hPF hp hMoment hμ I o k ω = some q)
    (hok : ArrivalOK I o k ω q) :
    Closure.Output.incomingArrival hPF hp hMoment hμ I o k ω =
      some ⟨q.1, q.2.walk.copy hok.1 hok.2.1, hok.2.2⟩ := by
  unfold Closure.Output.incomingArrival
  rw [hq, Option.bind_some]
  exact dite_eq_left hok

theorem incomingArrival_isSome_iff (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) :
    (Closure.Output.incomingArrival hPF hp hMoment hμ I o k ω).isSome ↔
      ∃ q, Closure.Output.incomingRoute hPF hp hMoment hμ I o k ω = some q ∧
        ArrivalOK I o k ω q := by
  constructor
  · intro h
    unfold Closure.Output.incomingArrival at h
    cases hq : Closure.Output.incomingRoute hPF hp hMoment hμ I o k ω with
    | none => simp [hq] at h
    | some q =>
      rw [hq, Option.bind_some] at h
      split_ifs at h with hok
      · exact ⟨q, rfl, hok⟩
      · simp at h
  · rintro ⟨q, hq, hok⟩
    rw [incomingArrival_eq hPF hp hMoment hμ I o k ω hq hok]
    rfl

theorem outgoingDeparture_eq (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) {q : ℤ × SIPath}
    (hq : Closure.Output.outgoingRoute hPF hp hMoment hμ I o j ω = some q)
    (hok : DepartureOK I o j ω q) :
    Closure.Output.outgoingDeparture hPF hp hMoment hμ I o j ω =
      some ⟨q.1, q.2.walk.copy hok.1 hok.2.1, hok.2.2⟩ := by
  unfold Closure.Output.outgoingDeparture
  rw [hq, Option.bind_some]
  exact dite_eq_left hok

theorem outgoingDeparture_isSome_iff (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) :
    (Closure.Output.outgoingDeparture hPF hp hMoment hμ I o j ω).isSome ↔
      ∃ q, Closure.Output.outgoingRoute hPF hp hMoment hμ I o j ω = some q ∧
        DepartureOK I o j ω q := by
  constructor
  · intro h
    unfold Closure.Output.outgoingDeparture at h
    cases hq : Closure.Output.outgoingRoute hPF hp hMoment hμ I o j ω with
    | none => simp [hq] at h
    | some q =>
      rw [hq, Option.bind_some] at h
      split_ifs at h with hok
      · exact ⟨q, rfl, hok⟩
      · simp at h
  · rintro ⟨q, hq, hok⟩
    rw [outgoingDeparture_eq hPF hp hMoment hμ I o j ω hq hok]
    rfl

theorem measurableSet_incomingArrival_isSome (I : Run P p S) (o : Fin 2) (k : ℤ) :
    MeasurableSet {ω | (Closure.Output.incomingArrival hPF hp hMoment hμ I o k ω).isSome} := by
  simp only [incomingArrival_isSome_iff]
  refine (fiberMeasurable_incomingRoute hPF hp hMoment hμ I o k).measurableSet_select
    (C := fun x ω => ∃ q, x = some q ∧ ArrivalOK I o k ω q) fun x => ?_
  cases x with
  | none => simp
  | some q =>
    simp only [Option.some.injEq, exists_eq_left']
    exact measurableSet_arrivalOK I o k q

theorem measurableSet_outgoingDeparture_isSome (I : Run P p S) (o : Fin 2) (j : ℤ) :
    MeasurableSet {ω | (Closure.Output.outgoingDeparture hPF hp hMoment hμ I o j ω).isSome} := by
  simp only [outgoingDeparture_isSome_iff]
  refine (fiberMeasurable_outgoingRoute hPF hp hMoment hμ I o j).measurableSet_select
    (C := fun x ω => ∃ q, x = some q ∧ DepartureOK I o j ω q) fun x => ?_
  cases x with
  | none => simp
  | some q =>
    simp only [Option.some.injEq, exists_eq_left']
    exact measurableSet_departureOK I o j q

theorem incomingArrival_get (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω)
    (h : (Closure.Output.incomingArrival hPF hp hMoment hμ I o k ω).isSome) :
    ((Closure.Output.incomingArrival hPF hp hMoment hμ I o k ω).get h).occurrence =
        ((Closure.Output.incomingRoute hPF hp hMoment hμ I o k ω).map Prod.fst).getD 0 ∧
      ((Closure.Output.incomingArrival hPF hp hMoment hμ I o k ω).get h).path.length =
        ((Closure.Output.incomingRoute hPF hp hMoment hμ I o k ω).map
          fun q => q.2.walk.length).getD 0 ∧
      ∀ m, ((Closure.Output.incomingArrival hPF hp hMoment hμ I o k ω).get h).path.getVert m =
        ((Closure.Output.incomingRoute hPF hp hMoment hμ I o k ω).map
          fun q => q.2.walk.getVert m).getD 0 := by
  obtain ⟨q, hq, hok⟩ := (incomingArrival_isSome_iff hPF hp hMoment hμ I o k ω).mp h
  rw [Option.get_of_eq_some h (incomingArrival_eq hPF hp hMoment hμ I o k ω hq hok), hq]
  simp only [Option.map_some, Option.getD_some, SimpleGraph.Walk.length_copy,
    SimpleGraph.Walk.getVert_copy, implies_true, and_self]

theorem outgoingDeparture_get (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω)
    (h : (Closure.Output.outgoingDeparture hPF hp hMoment hμ I o j ω).isSome) :
    ((Closure.Output.outgoingDeparture hPF hp hMoment hμ I o j ω).get h).occurrence =
        ((Closure.Output.outgoingRoute hPF hp hMoment hμ I o j ω).map Prod.fst).getD 0 ∧
      ((Closure.Output.outgoingDeparture hPF hp hMoment hμ I o j ω).get h).suffix.length =
        ((Closure.Output.outgoingRoute hPF hp hMoment hμ I o j ω).map
          fun q => q.2.walk.length).getD 0 ∧
      ∀ m, ((Closure.Output.outgoingDeparture hPF hp hMoment hμ I o j ω).get h).suffix.getVert m =
        ((Closure.Output.outgoingRoute hPF hp hMoment hμ I o j ω).map
          fun q => q.2.walk.getVert m).getD 0 := by
  obtain ⟨q, hq, hok⟩ := (outgoingDeparture_isSome_iff hPF hp hMoment hμ I o j ω).mp h
  rw [Option.get_of_eq_some h (outgoingDeparture_eq hPF hp hMoment hμ I o j ω hq hok), hq]
  simp only [Option.map_some, Option.getD_some, SimpleGraph.Walk.length_copy,
    SimpleGraph.Walk.getVert_copy, implies_true, and_self]

/-- The exact statement of I7 (`Closure.Improvement.measurable_fields`), used as a premise. -/
abbrev I7Statement : Prop :=
  ∀ (S : Schedule μ) (I : Run P p S) (o : Fin 2) (i : ℤ),
    Measurable (Closure.Improvement.baseline hPF hp hMoment hμ I o i) ∧
      Measurable (Closure.Improvement.error hPF hp hMoment hμ I o i) ∧
      Measurable (Closure.Improvement.cutGauge hPF hp hMoment hμ I o i) ∧
      Measurable (Closure.Improvement.spare hPF hp hMoment hμ I o i) ∧
      (∀ side, Measurable (Closure.Improvement.transition hPF hp hMoment hμ I o side i)) ∧
      ∀ side j, Measurable (Closure.Improvement.transitionLink hPF hp hMoment hμ I o side i j)

/-- **The tests of the output record are measurable.** -/
theorem tests_measurable (hI7 : I7Statement hPF hp hMoment hμ) (I : Run P p S) (o : Fin 2)
    (j : ℤ) :
    Measurable (fun ω => Closure.Output.incomingTest hPF hp hMoment hμ I o ω j) ∧
      Measurable (fun ω => Closure.Output.outgoingTest hPF hp hMoment hμ I o ω j) := by
  have ht (side : Fin 2) := (hI7 S I o j).2.2.2.2.1 side
  refine ⟨measurableSet_setOfPred.mp ?_, measurableSet_setOfPred.mp ?_⟩
  · simp only [Closure.Output.incomingTest, Set.ofPred_and]
    exact (measurableSet_le (continuous_abs.measurable.comp (ht 0)) measurable_const).inter
      (measurableSet_incomingArrival_isSome hPF hp hMoment hμ I o j)
  · simp only [Closure.Output.outgoingTest, Set.ofPred_and]
    exact (measurableSet_le (continuous_abs.measurable.comp (ht 1)) measurable_const).inter
      (measurableSet_outgoingDeparture_isSome hPF hp hMoment hμ I o j)

end Gauged

/-- A dependent `if` read through a measurable observable. -/
theorem measurable_dite_obs {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {p : Ω → Prop} {_ : DecidablePred p} (hp : MeasurableSet {ω | p ω}) {v : ∀ ω, p ω → β}
    {g : Ω → β} (hg : Measurable g) (hv : ∀ ω h, v ω h = g ω) (d : β) :
    Measurable (fun ω => if h : p ω then v ω h else d) := by
  have he : (fun ω => if h : p ω then v ω h else d) = fun ω => if p ω then g ω else d := by
    funext ω
    split_ifs with h
    · exact hv ω h
    · rfl
  rw [he]
  exact Measurable.ite hp hg measurable_const

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **U7, proved from I7.** The transition records, with defaults off their tests, are
measurable. -/
theorem transitionPieces_measurable (hI7 : I7Statement hPF hp hMoment hμ) (I : Run P p S)
    (o : Fin 2) (j : ℤ) :
    (Measurable fun ω => if h : Closure.Output.incomingTest hPF hp hMoment hμ I o ω j then
        ((Closure.Output.pieces hPF hp hMoment hμ I o ω).incoming j h).occurrence else 0) ∧
    (Measurable fun ω => if h : Closure.Output.incomingTest hPF hp hMoment hμ I o ω j then
        ((Closure.Output.pieces hPF hp hMoment hμ I o ω).incoming j h).path.length else 0) ∧
    (∀ m : ℕ, Measurable fun ω => if h : Closure.Output.incomingTest hPF hp hMoment hμ I o ω j then
        ((Closure.Output.pieces hPF hp hMoment hμ I o ω).incoming j h).path.getVert m else 0) ∧
    (Measurable fun ω => if h : Closure.Output.outgoingTest hPF hp hMoment hμ I o ω j then
        ((Closure.Output.pieces hPF hp hMoment hμ I o ω).outgoing j h).occurrence else 0) ∧
    (Measurable fun ω => if h : Closure.Output.outgoingTest hPF hp hMoment hμ I o ω j then
        ((Closure.Output.pieces hPF hp hMoment hμ I o ω).outgoing j h).suffix.length else 0) ∧
    (∀ m : ℕ, Measurable fun ω => if h : Closure.Output.outgoingTest hPF hp hMoment hμ I o ω j then
        ((Closure.Output.pieces hPF hp hMoment hμ I o ω).outgoing j h).suffix.getVert m else 0) := by
  have hm := measurableSet_setOfPred.mpr (tests_measurable hPF hp hMoment hμ hI7 I o j).1
  have hp' := measurableSet_setOfPred.mpr (tests_measurable hPF hp hMoment hμ hI7 I o j).2
  have hi := fiberMeasurable_incomingRoute hPF hp hMoment hμ I o j
  have ho := fiberMeasurable_outgoingRoute hPF hp hMoment hμ I o j
  refine ⟨?_, ?_, fun m => ?_, ?_, ?_, fun m => ?_⟩
  · exact measurable_dite_obs hm ((hi.comp fun x => (x.map Prod.fst).getD 0).measurable)
      (fun ω h => (incomingArrival_get hPF hp hMoment hμ I o j ω h.2).1) 0
  · exact measurable_dite_obs hm
      ((hi.comp fun x => (x.map fun q => q.2.walk.length).getD 0).measurable)
      (fun ω h => (incomingArrival_get hPF hp hMoment hμ I o j ω h.2).2.1) 0
  · exact measurable_dite_obs hm
      ((hi.comp fun x => (x.map fun q => q.2.walk.getVert m).getD 0).measurable)
      (fun ω h => (incomingArrival_get hPF hp hMoment hμ I o j ω h.2).2.2 m) 0
  · exact measurable_dite_obs hp' ((ho.comp fun x => (x.map Prod.fst).getD 0).measurable)
      (fun ω h => (outgoingDeparture_get hPF hp hMoment hμ I o j ω h.2).1) 0
  · exact measurable_dite_obs hp'
      ((ho.comp fun x => (x.map fun q => q.2.walk.length).getD 0).measurable)
      (fun ω h => (outgoingDeparture_get hPF hp hMoment hμ I o j ω h.2).2.1) 0
  · exact measurable_dite_obs hp'
      ((ho.comp fun x => (x.map fun q => q.2.walk.getVert m).getD 0).measurable)
      (fun ω h => (outgoingDeparture_get hPF hp hMoment hμ I o j ω h.2).2.2 m) 0

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput
