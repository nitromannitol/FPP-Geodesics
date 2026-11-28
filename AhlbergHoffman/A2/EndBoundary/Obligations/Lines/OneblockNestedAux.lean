/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Helpers: the nested states of `lem:oneblock` and their countable partitions

Part IV, Section 2.1. The stage-`s` state is a pair of a finite set of
prescribed vertices and a finite list of old avoidance bounds, an element of a countable type. The
state of stage `s + 1` is computed from the state of stage `s`, the central window `|j| ≤ s + 1` of the
selected line and its endpoint `m`. Measurability of the nested choices is the measurability of a
countable partition by the stage states, each part being a finite intersection of events of the
previous stage.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.EndBoundary

/-! ### Countable partitions -/

/-- A property depending measurably on a countably-valued measurable partition is measurable. -/
theorem oneblockNested_measurableSet_dep {σ : Type*} [Countable σ] {st : Config → σ}
    (hst : ∀ x, MeasurableSet {ω | st ω = x}) (R : σ → Config → Prop)
    (hR : ∀ x, MeasurableSet {ω | R x ω}) : MeasurableSet {ω | R (st ω) ω} := by
  have h : {ω | R (st ω) ω} = ⋃ x, {ω | st ω = x} ∩ {ω | R x ω} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iUnion fun x => (hst x).inter (hR x)

/-- A function on a countably-valued measurable partition, measurable on each part. -/
theorem oneblockNested_measurable_dep {σ α : Type*} [Countable σ] [MeasurableSpace α]
    {st : Config → σ} (hst : ∀ x, MeasurableSet {ω | st ω = x}) (F : σ → Config → α)
    (hF : ∀ x, Measurable (F x)) : Measurable fun ω => F (st ω) ω :=
  fun _ hA => oneblockNested_measurableSet_dep hst (fun x ω => F x ω ∈ _) (fun x => hF x hA)

/-! ### The states -/

/-- The state of a stage: the finite set of prescribed vertices `q i = x` and the list of old
avoidance bounds `(a, b, M)`. -/
abbrev OneblockNestedState : Type := Finset (ℤ × (ℤ × ℤ)) × List (ℤ × ℤ × ℕ)

/-- The central window `|j| ≤ s + 1` prescribed at stage `s + 1`. -/
def oneblockNestedWindow (s : ℕ) : Finset ℤ := Finset.Icc (-((s : ℤ) + 1)) ((s : ℤ) + 1)

theorem oneblockNested_mem_window {s : ℕ} {j : ℤ} : j ∈ oneblockNestedWindow s ↔ |j| ≤ (s : ℤ) + 1 := by
  simp [oneblockNestedWindow, abs_le]

/-- The block `(a, b, k)` added at stage `s`, with endpoint `m`: the positive arm `[k, m]` for even `s` and
the negative arm `[-m, -k]` for odd `s`, `k = s / 2 + 1`. -/
def oneblockNestedBlock (s m : ℕ) : ℤ × ℤ × ℕ :=
  (if s % 2 = 0 then ((s / 2 + 1 : ℕ) : ℤ) else -(m : ℤ),
    if s % 2 = 0 then (m : ℤ) else -((s / 2 + 1 : ℕ) : ℤ), s / 2 + 1)

/-- The state of stage `s + 1` from the state of stage `s`, the window of the selected line and its
endpoint `m`. -/
def oneblockNestedNext (s : ℕ) (st : OneblockNestedState) (g : ↥(oneblockNestedWindow s) → ℤ × ℤ)
    (m : ℕ) : OneblockNestedState :=
  (Finset.univ.image fun j : ↥(oneblockNestedWindow s) => ((j : ℤ), g j),
    st.2 ++ [oneblockNestedBlock s m])

/-- The stage states, given the selection of a line `W s st` and an endpoint `mm s st` for the state
`st` at stage `s`. -/
def oneblockNestedState (W : ℕ → OneblockNestedState → Config → ℤ → ℤ × ℤ)
    (mm : ℕ → OneblockNestedState → Config → ℕ) : ℕ → Config → OneblockNestedState
  | 0, _ => (∅, [])
  | s + 1, ω =>
    oneblockNestedNext s (oneblockNestedState W mm s ω)
      (fun j => W s (oneblockNestedState W mm s ω) ω j) (mm s (oneblockNestedState W mm s ω) ω)

theorem oneblockNestedState_zero (W : ℕ → OneblockNestedState → Config → ℤ → ℤ × ℤ)
    (mm : ℕ → OneblockNestedState → Config → ℕ) (ω : Config) :
    oneblockNestedState W mm 0 ω = (∅, []) := rfl

theorem oneblockNestedState_succ (W : ℕ → OneblockNestedState → Config → ℤ → ℤ × ℤ)
    (mm : ℕ → OneblockNestedState → Config → ℕ) (s : ℕ) (ω : Config) :
    oneblockNestedState W mm (s + 1) ω =
      oneblockNestedNext s (oneblockNestedState W mm s ω)
        (fun j => W s (oneblockNestedState W mm s ω) ω j) (mm s (oneblockNestedState W mm s ω) ω) :=
  rfl

theorem oneblockNested_mem_next_fst {s : ℕ} {st : OneblockNestedState}
    {g : ↥(oneblockNestedWindow s) → ℤ × ℤ} {m : ℕ} {c : ℤ × (ℤ × ℤ)}
    (hc : c ∈ (oneblockNestedNext s st g m).1) :
    ∃ j : ↥(oneblockNestedWindow s), ((j : ℤ), g j) = c := by
  simpa [oneblockNestedNext] using hc

theorem oneblockNested_window_mem_next_fst {s : ℕ} {st : OneblockNestedState}
    {g : ↥(oneblockNestedWindow s) → ℤ × ℤ} {m : ℕ} (j : ↥(oneblockNestedWindow s)) :
    ((j : ℤ), g j) ∈ (oneblockNestedNext s st g m).1 := by
  simp [oneblockNestedNext]

theorem oneblockNestedNext_snd (s : ℕ) (st : OneblockNestedState)
    (g : ↥(oneblockNestedWindow s) → ℤ × ℤ) (m : ℕ) :
    (oneblockNestedNext s st g m).2 = st.2 ++ [oneblockNestedBlock s m] := rfl

/-- The block of stage `s` stays in the list of bounds of every later state. -/
theorem oneblockNested_block_mem (W : ℕ → OneblockNestedState → Config → ℤ → ℤ × ℤ)
    (mm : ℕ → OneblockNestedState → Config → ℕ) (ω : Config) (s : ℕ) :
    ∀ s' : ℕ, s + 1 ≤ s' →
      oneblockNestedBlock s (mm s (oneblockNestedState W mm s ω) ω) ∈
        (oneblockNestedState W mm s' ω).2 := by
  intro s' hs'
  induction s', hs' using Nat.le_induction with
  | base =>
    rw [oneblockNestedState_succ, oneblockNestedNext_snd]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  | succ s' _ ih =>
    rw [oneblockNestedState_succ, oneblockNestedNext_snd]
    exact List.mem_append_left _ ih

/-- The block of every stage is well formed (`a ≤ b`) once its endpoint satisfies `k ≤ m`. -/
theorem oneblockNestedBlock_le {s m : ℕ} (h : s / 2 + 1 ≤ m) :
    (oneblockNestedBlock s m).1 ≤ (oneblockNestedBlock s m).2.1 := by
  unfold oneblockNestedBlock
  dsimp only
  split_ifs
  · exact_mod_cast h
  · have : ((s / 2 + 1 : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast h
    omega

/-! ### Measurability of the states -/

/-- The state obtained from a measurable window and endpoint is a measurable partition. -/
theorem oneblockNested_measurableSet_next (s : ℕ) (st : OneblockNestedState)
    {W : Config → ℤ → ℤ × ℤ} {mm : Config → ℕ} (hW : ∀ j, Measurable fun ω => W ω j)
    (hm : ∀ r, MeasurableSet {ω | mm ω = r}) (x : OneblockNestedState) :
    MeasurableSet {ω | oneblockNestedNext s st (fun j => W ω j) (mm ω) = x} := by
  have hΦ : Measurable fun ω => ((fun j : ↥(oneblockNestedWindow s) => W ω j), mm ω) :=
    (measurable_pi_iff (g := fun ω (j : ↥(oneblockNestedWindow s)) => W ω j)).2 (fun j => hW j)
      |>.prodMk (measurable_to_countable' fun r => hm r)
  exact hΦ (Set.Countable.measurableSet (Set.to_countable
    {p : (↥(oneblockNestedWindow s) → ℤ × ℤ) × ℕ | oneblockNestedNext s st p.1 p.2 = x}))

/-- The stage states are measurable partitions of `Config`. -/
theorem oneblockNested_state_measurable (W : ℕ → OneblockNestedState → Config → ℤ → ℤ × ℤ)
    (mm : ℕ → OneblockNestedState → Config → ℕ)
    (hmm : ∀ s st r, MeasurableSet {ω | mm s st ω = r})
    (hW : ∀ s st j, Measurable fun ω => W s st ω j) :
    ∀ s x, MeasurableSet {ω | oneblockNestedState W mm s ω = x} := by
  intro s
  induction s with
  | zero =>
    intro x
    show MeasurableSet {_ω : Config | ((∅, []) : OneblockNestedState) = x}
    exact MeasurableSet.const _
  | succ s ih =>
    intro x
    exact oneblockNested_measurableSet_dep (ih) (fun st ω =>
      oneblockNestedNext s st (fun j => W s st ω j) (mm s st ω) = x)
      (fun st => oneblockNested_measurableSet_next s st (hW s st) (hmm s st) x)

/-! ### Feasibility of a state and of its extension -/

/-- Some injective bigeodesic through `o` satisfies the prescription and the old bounds of `st`. -/
def oneblockNestedFe (o : ℤ × ℤ) (st : OneblockNestedState) (ω : Config) : Prop :=
  ∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
    q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ st.1, q c.1 = c.2) ∧
      ∀ b ∈ st.2, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)

/-- The event `J` of stage `s` for the state `st`: the state is feasible with a further interval of the
sign of stage `s` and the bound `k = s / 2 + 1`. -/
def oneblockNestedJ (o : ℤ × ℤ) (s : ℕ) (st : OneblockNestedState) : Set Config :=
  {ω | ∃ m : ℕ, s / 2 + 1 ≤ m ∧ ∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
    q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ st.1, q c.1 = c.2) ∧
      (∀ b ∈ st.2, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
      BlockTest ω q hq (if decide (s % 2 = 0) then ((s / 2 + 1 : ℕ) : ℤ) else -(m : ℤ))
        (if decide (s % 2 = 0) then (m : ℤ) else -((s / 2 + 1 : ℕ) : ℤ)) ((s / 2 + 1 : ℕ) : ℝ)}

theorem oneblockNestedBlock_eq (s m : ℕ) :
    (oneblockNestedBlock s m).1 = (if decide (s % 2 = 0) then ((s / 2 + 1 : ℕ) : ℤ) else -(m : ℤ)) ∧
    (oneblockNestedBlock s m).2.1 = (if decide (s % 2 = 0) then (m : ℤ) else -((s / 2 + 1 : ℕ) : ℤ)) ∧
    (oneblockNestedBlock s m).2.2 = s / 2 + 1 := by
  simp [oneblockNestedBlock]

end AhlbergHoffman.A2.EndBoundary
