/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.Carrier
public import AhlbergHoffman.Strict.R415.Recipes.Primary.Measurable
import Mathlib.Tactic

/-! # Countable-valued random variables measurable fibre by fibre

The pieces of the output (selected links, forward road portions, transition routes, primary
walks) take values in countable types (`SIPath`, options and products of them) that carry no
measurable structure. `FiberMeasurable f` asks every fibre `{ω | f ω = a}` to be measurable; the
lemmas below are the countable-selection calculus for it (constants, pairs, deterministic images,
selection by a countable random index, `Option.bind`, dependent `if` with an injective
observable), and its link with `Measurable` for countable measurable codomains. Lattice walks
are handled through their endpoints and supports (`siPath_eq_iff`); forward road portions have
the explicit support `R(a), R(a+1), …, R(b)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput

open Integrator

/-! ### The fibre calculus -/

section Fiber

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A random variable all of whose fibres are measurable. -/
def FiberMeasurable {α : Type*} (f : Ω → α) : Prop := ∀ a, MeasurableSet {ω | f ω = a}

namespace FiberMeasurable

theorem const {α : Type*} (a : α) : FiberMeasurable (fun _ : Ω => a) :=
  fun _ => MeasurableSet.const _

theorem of_measurable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {f : Ω → α}
    (hf : Measurable f) : FiberMeasurable f :=
  fun a => hf (measurableSet_singleton a)

theorem measurable {α : Type*} [MeasurableSpace α] [Countable α] {f : Ω → α}
    (hf : FiberMeasurable f) : Measurable f :=
  measurable_to_countable' fun a => hf a

theorem measurableSet {α : Type*} [Countable α] {f : Ω → α} (hf : FiberMeasurable f)
    (s : Set α) : MeasurableSet {ω | f ω ∈ s} := by
  have he : {ω | f ω ∈ s} = ⋃ a ∈ s, {ω | f ω = a} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, exists_eq_right']
  rw [he]
  exact MeasurableSet.biUnion (Set.to_countable s) fun a _ => hf a

theorem comp {α β : Type*} [Countable α] {f : Ω → α} (hf : FiberMeasurable f) (g : α → β) :
    FiberMeasurable (fun ω => g (f ω)) :=
  fun b => hf.measurableSet {a | g a = b}

/-- Selection by a countable random index. -/
theorem select {α β : Type*} [Countable α] {f : Ω → α} (hf : FiberMeasurable f)
    {g : α → Ω → β} (hg : ∀ a, FiberMeasurable (g a)) :
    FiberMeasurable (fun ω => g (f ω) ω) := by
  intro b
  have he : {ω | g (f ω) ω = b} = ⋃ a, {ω | f ω = a} ∩ {ω | g a ω = b} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨a, ha, h⟩ => ha ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun a => (hf a).inter (hg a b)

/-- A measurable event read through a countable random index. -/
theorem measurableSet_select {α : Type*} [Countable α] {f : Ω → α} (hf : FiberMeasurable f)
    {C : α → Ω → Prop} (hC : ∀ a, MeasurableSet {ω | C a ω}) :
    MeasurableSet {ω | C (f ω) ω} := by
  have he : {ω | C (f ω) ω} = ⋃ a, {ω | f ω = a} ∩ {ω | C a ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨a, ha, h⟩ => ha ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun a => (hf a).inter (hC a)

/-- A measurable function read through a countable random index. -/
theorem measurable_select {α β : Type*} [Countable α] [MeasurableSpace β] {f : Ω → α}
    (hf : FiberMeasurable f) {g : α → Ω → β} (hg : ∀ a, Measurable (g a)) :
    Measurable (fun ω => g (f ω) ω) := by
  intro s hs
  exact hf.measurableSet_select (C := fun a ω => g a ω ∈ s) fun a => hg a hs

theorem prodMk {α β : Type*} {f : Ω → α} {g : Ω → β} (hf : FiberMeasurable f)
    (hg : FiberMeasurable g) : FiberMeasurable (fun ω => (f ω, g ω)) := by
  intro ab
  have he : {ω | (f ω, g ω) = ab} = {ω | f ω = ab.1} ∩ {ω | g ω = ab.2} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, Prod.ext_iff]
  rw [he]
  exact (hf _).inter (hg _)

theorem ite {α : Type*} {p : Ω → Prop} {_ : DecidablePred p} (hp : MeasurableSet {ω | p ω})
    {f g : Ω → α}
    (hf : FiberMeasurable f) (hg : FiberMeasurable g) :
    FiberMeasurable (fun ω => if p ω then f ω else g ω) := by
  intro a
  have he : {ω | (if p ω then f ω else g ω) = a} =
      ({ω | p ω} ∩ {ω | f ω = a}) ∪ ({ω | p ω}ᶜ ∩ {ω | g ω = a}) := by
    ext ω
    by_cases h : p ω <;> simp [h]
  rw [he]
  exact (hp.inter (hf a)).union (hp.compl.inter (hg a))

theorem bind {α β : Type*} [Countable α] {f : Ω → Option α} (hf : FiberMeasurable f)
    {g : α → Ω → Option β} (hg : ∀ a, FiberMeasurable (g a)) :
    FiberMeasurable (fun ω => (f ω).bind fun a => g a ω) := by
  refine hf.select (g := fun x ω => x.bind fun a => g a ω) fun x => ?_
  cases x with
  | none => exact const none
  | some a => exact hg a

/-- A dependent `if` whose value is read off by an injective observable. -/
theorem dite_some {β γ : Type*} {E : Ω → Prop} {_ : DecidablePred E} (hE : MeasurableSet {ω | E ω})
    (obs : β → γ) (hobs : Function.Injective obs) {v : ∀ ω, E ω → β} {k : Ω → γ}
    (hk : FiberMeasurable k) (hv : ∀ ω (h : E ω), obs (v ω h) = k ω) :
    FiberMeasurable (fun ω => if h : E ω then some (v ω h) else none) := by
  intro b
  cases b with
  | none =>
    have he : {ω | (if h : E ω then some (v ω h) else none) = none} = {ω | E ω}ᶜ := by
      ext ω
      by_cases h : E ω <;> simp [h]
    rw [he]
    exact hE.compl
  | some b =>
    have he : {ω | (if h : E ω then some (v ω h) else none) = some b} =
        {ω | E ω} ∩ {ω | k ω = obs b} := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff]
      by_cases h : E ω
      · simp only [h, dite_true, Option.some.injEq, true_and]
        rw [← hv ω h]
        exact hobs.eq_iff.symm
      · simp [h]
    rw [he]
    exact hE.inter (hk _)

/-- A finite list of measurable lattice-valued coordinates. -/
theorem list_map_range {f : ℕ → Ω → ℤ × ℤ} (hf : ∀ k, Measurable (f k)) (n : ℕ) :
    FiberMeasurable (fun ω => (List.range n).map fun k => f k ω) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.map_nil]
    exact const []
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    exact (ih.prodMk (of_measurable (hf n))).comp (fun x => x.1 ++ [x.2])

end FiberMeasurable

end Fiber

/-! ### Lattice paths with endpoints -/

theorem siPath_eq_iff {P Q : SIPath} :
    P = Q ↔ P.start = Q.start ∧ P.finish = Q.finish ∧ P.walk.support = Q.walk.support :=
  ⟨fun h => h ▸ ⟨rfl, rfl, rfl⟩, fun h => Deterministic.Slots.siPath_ext h.1 h.2.1 h.2.2⟩

/-- The observable of a path: endpoints and support. -/
def pathData (P : SIPath) : (ℤ × ℤ) × (ℤ × ℤ) × List (ℤ × ℤ) :=
  (P.start, P.finish, P.walk.support)

theorem pathData_injective : Function.Injective pathData := fun _ _ h =>
  siPath_eq_iff.mpr ⟨congrArg (·.1) h, congrArg (·.2.1) h, congrArg (·.2.2) h⟩

instance countable_siPath : Countable SIPath := pathData_injective.countable

section Paths

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Forward road portions -/

theorem support_forwardPortion (R : ParametrizedWalk) (a b : ℤ) (h : a ≤ b) :
    (Deterministic.Slots.forwardPortion R a b h).support =
      (List.range ((b - a).toNat + 1)).map fun k : ℕ => R.1.1 (a + (k : ℤ)) := by
  simp only [Deterministic.Slots.forwardPortion, P1.occurrenceWalk,
    SimpleGraph.Walk.support_copy, Planar.support_seqWalk, zero_add]

/-- Endpoints and support of the forward portion from `a` to `b`, on every input. -/
def forwardData (R : ParametrizedWalk) (a b : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) × List (ℤ × ℤ) :=
  (R.1.1 a, R.1.1 b, (List.range ((b - a).toNat + 1)).map fun k : ℕ => R.1.1 (a + (k : ℤ)))

theorem pathData_forwardPortion (R : ParametrizedWalk) (a b : ℤ) (h : a ≤ b) :
    pathData ⟨_, _, Deterministic.Slots.forwardPortion R a b h⟩ = forwardData R a b := by
  simp only [pathData, forwardData, support_forwardPortion]

theorem fiberMeasurable_forwardData {R : Ω → ParametrizedWalk} (hR : Measurable R)
    {a b : Ω → ℤ} (ha : Measurable a) (hb : Measurable b) :
    FiberMeasurable (fun ω => forwardData (R ω) (a ω) (b ω)) :=
  (FiberMeasurable.of_measurable (ha.prodMk hb)).select
    (g := fun ab ω => forwardData (R ω) ab.1 ab.2)
    fun _ => (FiberMeasurable.of_measurable
      (Recipes.Primary.measurable_vertex hR measurable_const)).prodMk
        ((FiberMeasurable.of_measurable
          (Recipes.Primary.measurable_vertex hR measurable_const)).prodMk
          (FiberMeasurable.list_map_range
            (fun _ => Recipes.Primary.measurable_vertex hR measurable_const) _))

theorem measurableSet_le_int {a b : Ω → ℤ} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {ω | a ω ≤ b ω} :=
  (FiberMeasurable.of_measurable (ha.prodMk hb)).measurableSet {x : ℤ × ℤ | x.1 ≤ x.2}

/-- `forwardSI` between measurable occurrences of a measurable road. -/
theorem fiberMeasurable_forwardSI {R : Ω → ParametrizedWalk} (hR : Measurable R)
    {a b : Ω → ℤ} (ha : Measurable a) (hb : Measurable b) :
    FiberMeasurable (fun ω => Recipes.Output.forwardSI (R ω) (a ω) (b ω)) := by
  unfold Recipes.Output.forwardSI
  exact FiberMeasurable.dite_some (measurableSet_le_int ha hb) pathData pathData_injective
    (v := fun ω h => (⟨_, _, Deterministic.Slots.forwardPortion (R ω) (a ω) (b ω) h⟩ : SIPath))
    (fiberMeasurable_forwardData hR ha hb)
    (fun ω h => pathData_forwardPortion (R ω) (a ω) (b ω) h)

end Paths

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput
