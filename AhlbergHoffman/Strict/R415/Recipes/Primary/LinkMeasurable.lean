/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Primary.Measurable

/-! # Measurability of the link minimum

The extrema and a selected optimizer are measurable from the same local inputs; the
route types are enumerated by a fixed order of their relative edge and occurrence codes.

A vertex-ended link competitor is coded by its two wall occurrences and its vertex list,
a countable code. Whether a code is admissible depends on the walls only through the two
endpoint vertices, and its value is an explicit finite expression. The real infimum over
competitors is the real part of the `EReal` infimum over codes (with `⊤` for inadmissible
codes), which is measurable as a countable infimum.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Primary

open Integrator Deterministic.Slots

/-! ### Walk costs as list sums -/

/-- The cost of consecutive steps of a vertex list. -/
def listCost (c : Config) : List (ℤ × ℤ) → ℝ
  | x :: y :: rest => edgeWeight c x y + listCost c (y :: rest)
  | _ => 0

theorem walkCost_eq_listCost (c : Config) {x y : ℤ × ℤ} (p : grid.Walk x y) :
    (walkCost c p : ℝ) = listCost c p.support := by
  induction p with
  | nil => simp [walkCost, listCost]
  | @cons u v w hadj q ih =>
    have hs : q.support = v :: q.support.tail := (SimpleGraph.Walk.cons_tail_support q).symm
    rw [SimpleGraph.Walk.support_cons, hs, listCost, ← hs, ← ih]
    simp only [walkCost, SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons,
      NNReal.coe_add, edgeWeight, hadj, dite_true]
    rfl

/-! ### The real infimum through `EReal` -/

/-! ### Codes of link competitors -/

/-- The admissibility of a vertex list as a link route between two endpoint vertices:
a walk with this support, of positive length, in the band and strip,
with the all-pairs drawdown bound. -/
def RouteGood (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n row L U band back : ℝ) (x y : ℤ × ℤ)
    (vs : List (ℤ × ℤ)) : Prop :=
  ∃ p : grid.Walk x y, p.support = vs ∧ 0 < p.length ∧
    (∀ (k : Fin p.length) (θ : unitInterval),
      |frame ((1 / n) • finiteWalkPoint p k θ) 1 - row| ≤ band) ∧
    (∀ (k : Fin p.length) (θ : unitInterval),
      L - back ≤ frame ((1 / n) • finiteWalkPoint p k θ) 0 ∧
        frame ((1 / n) • finiteWalkPoint p k θ) 0 ≤ U + back) ∧
    (∀ (k l : Fin p.length) (θ φ : unitInterval), InTraversalOrder k l θ φ →
      frame ((1 / n) • finiteWalkPoint p k θ) 0 - back ≤
        frame ((1 / n) • finiteWalkPoint p l φ) 0)

/-- The value of a coded route, as in `linkValue`. -/
def codeValue (h : Plane →L[ℝ] ℝ) (c : Config) (W₀ W₁ : ParametrizedWalk) (a b : ℝ)
    (κ : ℤ × ℤ × List (ℤ × ℤ)) : ℝ :=
  P2.rawOccurrenceCost h c W₀ a κ.1 +
    (listCost c κ.2.2 - h (toPlane (W₁.1.1 κ.2.1) - toPlane (W₀.1.1 κ.1))) +
    P2.rawOccurrenceCost h c W₁ κ.2.1 b

/-! ### Measurability -/

section General

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_listCost {e : Ω → Config} (he : Measurable e) (vs : List (ℤ × ℤ)) :
    Measurable (fun ω => listCost (e ω) vs) := by
  induction vs with
  | nil => exact measurable_const
  | cons x rest ih =>
    cases rest with
    | nil => exact measurable_const
    | cons y rest' =>
      simp only [listCost]
      exact (measurable_edgeWeight he measurable_const measurable_const).add ih

end General

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}
  (I : Run P p S)

end AhlbergHoffman.Strict.R415.Recipes.Primary
