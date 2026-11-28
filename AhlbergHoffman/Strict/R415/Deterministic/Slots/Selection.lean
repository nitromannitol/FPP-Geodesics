/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Minimal
import Mathlib.Tactic.Linarith

/-! # First minimizers with code tie-breaking

The slot choice is local, commutes with translation by `A`, and
resolves ties by a fixed order. A candidate set is encoded in `ℕ`; the selected candidate
is a minimizer of the cost with the least code among minimizers, or `none` when no
candidate is eligible. This rule has at most one output. It exists as soon as every
sublevel set of an eligible cost is finite. An equivalence of candidate sets that preserves
eligibility and codes and shifts all costs by one common constant carries the selected
candidate to the selected candidate, which is the pointwise form of translation
covariance.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Deterministic.Slots

/-- `q` is the eligible minimizer of `cost` with least code, or `none` if nothing is
eligible. -/
def IsFirstMinimum {I : Type*} [Encodable I] (eligible : I → Prop) (cost : I → ℝ)
    (q : Option I) : Prop :=
  (q = none ↔ ¬∃ i, eligible i) ∧
    ∀ i, q = some i → eligible i ∧ (∀ j, eligible j → cost i ≤ cost j) ∧
      ∀ j, eligible j → cost j = cost i → Encodable.encode i ≤ Encodable.encode j

theorem IsFirstMinimum.unique {I : Type*} [Encodable I] {eligible : I → Prop} {cost : I → ℝ}
    {q r : Option I} (hq : IsFirstMinimum eligible cost q)
    (hr : IsFirstMinimum eligible cost r) : q = r := by
  cases q with
  | none =>
    cases r with
    | none => rfl
    | some j => exact ((hq.1.mp rfl) ⟨j, (hr.2 j rfl).1⟩).elim
  | some i =>
    cases r with
    | none => exact ((hr.1.mp rfl) ⟨i, (hq.2 i rfl).1⟩).elim
    | some j =>
      have hi := hq.2 i rfl
      have hj := hr.2 j rfl
      have hc : cost i = cost j := le_antisymm (hi.2.1 j hj.1) (hj.2.1 i hi.1)
      exact congrArg some (Encodable.encode_injective
        (le_antisymm (hi.2.2 j hj.1 hc.symm) (hj.2.2 i hi.1 hc)))

/-- A first minimizer exists when every sublevel set of an eligible cost is finite. -/
theorem exists_isFirstMinimum {I : Type*} [Encodable I] (eligible : I → Prop) (cost : I → ℝ)
    (hfin : ∀ i, eligible i → {j | eligible j ∧ cost j ≤ cost i}.Finite) :
    ∃ q, IsFirstMinimum eligible cost q := by
  by_cases hn : ∃ i, eligible i
  · obtain ⟨i₀, hi₀⟩ := hn
    let S := {j | eligible j ∧ cost j ≤ cost i₀}
    have hS : S.Finite := hfin i₀ hi₀
    obtain ⟨a, ha⟩ := hS.exists_minimalFor cost S ⟨i₀, hi₀, le_rfl⟩
    have haS : a ∈ S := ha.prop
    have hle (j : I) (hj : eligible j) : cost a ≤ cost j := by
      by_cases hji : cost j ≤ cost i₀
      · exact le_of_not_gt (ha.not_lt ⟨hj, hji⟩)
      · exact haS.2.trans (lt_of_not_ge hji).le
    let T := {j | j ∈ S ∧ cost j = cost a}
    have hT : T.Finite := hS.subset (fun j hj => hj.1)
    obtain ⟨b, hb⟩ := hT.exists_minimalFor Encodable.encode T ⟨a, haS, rfl⟩
    have hbT : b ∈ T := hb.prop
    refine ⟨some b, ⟨fun h => (Option.some_ne_none b h).elim,
      fun h => (h ⟨b, hbT.1.1⟩).elim⟩, ?_⟩
    intro i hi
    have hbi : b = i := Option.some_injective _ hi
    subst hbi
    refine ⟨hbT.1.1, fun j hj => hbT.2.trans_le (hle j hj), ?_⟩
    intro j hj hcj
    exact le_of_not_gt (hb.not_lt ⟨⟨hj, (hcj.trans hbT.2).le.trans haS.2⟩, hcj.trans hbT.2⟩)
  · exact ⟨none, iff_of_true rfl hn, fun i hi => (Option.some_ne_none i hi.symm).elim⟩

end AhlbergHoffman.Strict.R415.Deterministic.Slots
