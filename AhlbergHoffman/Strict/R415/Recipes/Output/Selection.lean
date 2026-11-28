/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Primary.LinkMeasurable
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Selection
import Mathlib.Tactic

/-! # The selected link: first minimizer of the coded link class

The link value is an attained minimum over vertex-ended
competitors; the selected optimizer is the first one in a fixed order of codes (route types
are enumerated by relative codes, and ties are resolved by a fixed order).

The link class between two walls is coded as in `Recipes.Primary.LinkMeasurable`: a code
`(l, r, vs)` is two wall occurrences and a vertex list, admissible when `RouteGood` holds,
with value `codeValue`. `firstMinimum` returns the first minimizer (least code among the
eligible minimizers) when it exists and `none` otherwise; it is total. A first minimizer
exists exactly when the infimum is attained (`exists_isFirstMinimum_of_attained`), and then
the selected code realizes the link minimum of `H5`. Attainment
itself is a separate statement (see `Attainment.lean`); it is not assumed here.
-/

@[expose] public noncomputable section

open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open Deterministic.Slots Recipes.Primary

/-- A first minimizer exists as soon as the infimum over eligible candidates is attained. -/
theorem exists_isFirstMinimum_of_attained {I : Type*} [Encodable I] (eligible : I → Prop)
    (cost : I → ℝ) (h : ∃ i, eligible i ∧ ∀ j, eligible j → cost i ≤ cost j) :
    ∃ q : Option I, IsFirstMinimum eligible cost q := by
  obtain ⟨i₀, hi₀, hmin⟩ := h
  let T : Set I := {j | eligible j ∧ cost j = cost i₀}
  have hT : T.Nonempty := ⟨i₀, hi₀, rfl⟩
  let b := (InvImage.wf Encodable.encode Nat.lt_wfRel.wf).min T hT
  have hbT : b ∈ T := WellFounded.min_mem _ T hT
  have hbmin : ∀ j ∈ T, ¬Encodable.encode j < Encodable.encode b := fun j hj =>
    WellFounded.not_lt_min (InvImage.wf Encodable.encode Nat.lt_wfRel.wf) T hj
  refine ⟨some b, ⟨fun h => (Option.some_ne_none b h).elim, fun h => (h ⟨i₀, hi₀⟩).elim⟩, ?_⟩
  intro i hi
  have hbi : b = i := Option.some_injective _ hi
  subst hbi
  refine ⟨hbT.1, fun j hj => hbT.2.trans_le (hmin j hj), ?_⟩
  intro j hj hcj
  exact le_of_not_gt (hbmin j ⟨hj, hcj.trans hbT.2⟩)

/-- The first minimizer when it exists, otherwise `none`. Total by construction. -/
def firstMinimum {I : Type*} [Encodable I] (eligible : I → Prop) (cost : I → ℝ) : Option I :=
  if h : ∃ q, IsFirstMinimum eligible cost q then h.choose else none

theorem firstMinimum_spec {I : Type*} [Encodable I] {eligible : I → Prop} {cost : I → ℝ}
    (h : ∃ q, IsFirstMinimum eligible cost q) :
    IsFirstMinimum eligible cost (firstMinimum eligible cost) := by
  unfold firstMinimum
  rw [dite_eq_left h]
  exact h.choose_spec

/-- A selected candidate is eligible and minimal. -/
theorem firstMinimum_some {I : Type*} [Encodable I] {eligible : I → Prop} {cost : I → ℝ}
    {i : I} (hi : firstMinimum eligible cost = some i) :
    eligible i ∧ ∀ j, eligible j → cost i ≤ cost j := by
  unfold firstMinimum at hi
  split_ifs at hi with h
  · exact ⟨(h.choose_spec.2 i hi).1, (h.choose_spec.2 i hi).2.1⟩

/-- On attainment the selection returns a candidate. -/
theorem firstMinimum_isSome {I : Type*} [Encodable I] {eligible : I → Prop} {cost : I → ℝ}
    (h : ∃ i, eligible i ∧ ∀ j, eligible j → cost i ≤ cost j) :
    (firstMinimum eligible cost).isSome := by
  obtain ⟨i₀, hi₀, _⟩ := h
  have hq := firstMinimum_spec (exists_isFirstMinimum_of_attained eligible cost ⟨i₀, hi₀, by
    assumption⟩)
  cases hsel : firstMinimum eligible cost with
  | none => exact ((hq.1.mp hsel) ⟨i₀, hi₀⟩).elim
  | some _ => rfl

/-! ### The link class coded by vertex lists -/

/-- Link codes: two wall occurrences and a vertex list. -/
abbrev LinkCode := ℤ × ℤ × List (ℤ × ℤ)

/-- Admissibility of a code for the link between `W₀` and `W₁`. -/
def CodeEligible (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n row L U band back : ℝ)
    (W₀ W₁ : ParametrizedWalk) (κ : LinkCode) : Prop :=
  RouteGood frame n row L U band back (W₀.1.1 κ.1) (W₁.1.1 κ.2.1) κ.2.2

/-- The selected link code: the first minimizer of `codeValue` over admissible codes. -/
def selectedLinkCode (h : Plane →L[ℝ] ℝ) (c : Config) (W₀ W₁ : ParametrizedWalk)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n row L U band back a b : ℝ) : Option LinkCode :=
  firstMinimum (CodeEligible frame n row L U band back W₀ W₁) (codeValue h c W₀ W₁ a b)

/-- The link competitor realized by an admissible code. -/
def competitorOfCode {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {n row L U band back : ℝ}
    {W₀ W₁ : ParametrizedWalk} (κ : LinkCode)
    (hκ : CodeEligible frame n row L U band back W₀ W₁ κ) :
    LinkCompetitor W₀ W₁ frame n row L U band back :=
  ⟨κ.1, κ.2.1, hκ.choose, hκ.choose_spec.2.1, hκ.choose_spec.2.2.1, hκ.choose_spec.2.2.2.1,
    hκ.choose_spec.2.2.2.2⟩

end AhlbergHoffman.Strict.R415.Recipes.Output
