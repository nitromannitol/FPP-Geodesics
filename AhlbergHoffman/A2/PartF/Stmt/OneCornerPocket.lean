/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartE.Core.Weight
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.Statements.Dir
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/-!
# Statements of `Obligations/OneCornerPocket.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/OneCornerPocket.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

/-- Statement of `integrable_drift_level` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F116 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C) {p u : Plane}
    (_ : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (_ : a ∈ (supportSet μ p).extremePoints ℝ)
    (_ : b ∈ (supportSet μ p).extremePoints ℝ) (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b),
    Integrable (drift C r₁ r₂ a) (plusMeasure (level C r₁ r₂) P u) ∧
      ∀ᵐ ξ ∂(crossMeasure (level C r₁ r₂) P), |drift C r₁ r₂ a ξ| ≤ 2 * PartE.boxWeight ξ.ω 2

/-- Statement of `ae_sum_drift_level` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F117 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C) {p u : Plane}
    (_ : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (_ : a ∈ (supportSet μ p).extremePoints ℝ)
    (_ : b ∈ (supportSet μ p).extremePoints ℝ) (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b),
    ∀ᵐ ξ ∂(plusMeasure (level C r₁ r₂) P u), ∀ N : ℕ,
      ∑ j ∈ Finset.range N, drift C r₁ r₂ a ((crossBack (level C r₁ r₂))^[j] ξ) =
        C.B r₂ ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N : ℤ))) -
          C.B a ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N : ℤ)))

/-- Statement of `ae_tendsto_driftSum_div_level` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F118 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C) {p u : Plane}
    (_ : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (_ : a ∈ (supportSet μ p).extremePoints ℝ)
    (_ : b ∈ (supportSet μ p).extremePoints ℝ) (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b),
    ∀ᵐ ξ ∂(plusMeasure (level C r₁ r₂) P u),
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
        (C.B r₂ ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N : ℤ))) -
          C.B a ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N : ℤ))))) atTop (𝓝 0)

/-- Statement of `condExp_drift_level_eq_zero` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F119 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C) {p u : Plane}
    (_ : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (_ : a ∈ (supportSet μ p).extremePoints ℝ)
    (_ : b ∈ (supportSet μ p).extremePoints ℝ) (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b),
    (plusMeasure (level C r₁ r₂) P u)[drift C r₁ r₂ a |
        MeasurableSpace.invariants (crossBack (level C r₁ r₂))] =ᵐ[plusMeasure (level C r₁ r₂) P u] 0

/-- Statement of `ae_induced_recurrence_level` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F120 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C) {p u : Plane}
    (_ : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (_ : a ∈ (supportSet μ p).extremePoints ℝ)
    (_ : b ∈ (supportSet μ p).extremePoints ℝ) (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b),
    ∀ᵐ ξ ∂(plusMeasure (level C r₁ r₂) P u), ∃ M : ℕ, 1 ≤ M ∧ ∃ N : ℕ → ℕ, StrictMono N ∧ 1 ≤ N 0 ∧
      ∀ k : ℕ,
        (passageTime ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xPlus (level C r₁ r₂) ξ 0) : ℝ) ≤ M ∧
        (passageTime ξ.ω (xMinus (level C r₁ r₂) ξ (-(N k : ℤ))) (xPlus (level C r₁ r₂) ξ (-(N k : ℤ))) :
          ℝ) ≤ M ∧
        |C.B a ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N k : ℤ))) -
          C.B r₂ ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N k : ℤ)))| < 1

/-- Statement of `ae_corner_rec_level` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F121 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C) {p u : Plane}
    (_ : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (_ : a ∈ (supportSet μ p).extremePoints ℝ)
    (_ : b ∈ (supportSet μ p).extremePoints ℝ) (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b),
    ∀ᵐ ξ ∂(plusMeasure (level C r₁ r₂) P u), ∃ M : ℕ, 1 ≤ M ∧ ∃ N : ℕ → ℕ, StrictMono N ∧ 1 ≤ N 0 ∧
      ∀ k : ℕ,
        |C.B a ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N k : ℤ))) -
          C.B r₂ ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N k : ℤ)))| ≤
            4 * (M : ℝ) + 1 ∧
        |C.B a ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xPlus (level C r₁ r₂) ξ (-(N k : ℤ))) -
          C.B r₁ ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xPlus (level C r₁ r₂) ξ (-(N k : ℤ)))| ≤
            4 * (M : ℝ) + 1

/-- Statement of `ae_pocketLine_isLine_level` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F122 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C) {r₁ r₂ : Slope} (_ : r₁ ∈ slopeSet P) (_ : r₂ ∈ slopeSet P),
    ∀ᵐ ω ∂P, ∀ ξ : State, ξ.ω = ω → IsCrossing (level C r₁ r₂) ξ →
      (∀ m n : ℤ, Disjoint (Set.range (leftRay C r₁ r₂ ξ m)) (Set.range (rightRay C r₁ r₂ ξ n))) ∧
        (∀ m n : ℤ, ¬ Coalesce (leftRay C r₁ r₂ ξ m) (rightRay C r₁ r₂ ξ n)) ∧
        ∀ m : ℤ, Planar.IsLine Planar.squareLattice (pocketLine C r₁ r₂ ξ m) ∧
          Tendsto (fun k : ℤ => ‖toPlane (pocketLine C r₁ r₂ ξ m k)‖) (cocompact ℤ) atTop

/-- Statement of `ae_orbit_cells_sides_level` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F123 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C) {r₁ r₂ : Slope} (_ : r₁ ∈ slopeSet P) (_ : r₂ ∈ slopeSet P),
    ∀ᵐ ω ∂P, ∀ ξ : State, ξ.ω = ω → IsCrossing (level C r₁ r₂) ξ → ∀ (m n : ℤ) (k : Fin 4),
      (m ≤ n → ¬ Planar.IsLeftOf (pocketLine C r₁ r₂ ξ m) (corner (crossAt (level C r₁ r₂) ξ n).q k)) ∧
      (n < m → ¬ Planar.IsRightOf (pocketLine C r₁ r₂ ξ m) (corner (crossAt (level C r₁ r₂) ξ n).q k))

/-- Statement of `ae_mem_pocketClosure_level` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F124 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C) {r₁ r₂ : Slope} (_ : r₁ ∈ slopeSet P) (_ : r₂ ∈ slopeSet P),
    ∀ᵐ ω ∂P, ∀ ξ : State, ξ.ω = ω → IsCrossing (level C r₁ r₂) ξ → ∀ m n : ℤ,
      (m < n → xMinus (level C r₁ r₂) ξ n ∈ pocketClosure C r₁ r₂ ξ m ∧
        xPlus (level C r₁ r₂) ξ n ∈ pocketClosure C r₁ r₂ ξ m) ∧
      (n < m → xMinus (level C r₁ r₂) ξ n ∈ outerVertices C r₁ r₂ ξ m ∪ Set.range (pocketLine C r₁ r₂ ξ m) ∧
        xPlus (level C r₁ r₂) ξ n ∈ outerVertices C r₁ r₂ ξ m ∪ Set.range (pocketLine C r₁ r₂ ξ m))

/-- Statement of `ae_endsCCW_iff_eventually_mem_outerVertices_level` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F125 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {C : Canon} (_ : IsCanon P C) {r₁ r₂ : Slope} (_ : r₁ ∈ slopeSet P)
    (_ : r₂ ∈ slopeSet P),
    ∀ᵐ ω ∂P, ∀ ξ : State, ξ.ω = ω → IsCrossing (level C r₁ r₂) ξ → ∀ (n : ℤ) (c : Ray),
      c ∈ rays ω (c 0) → ¬ Coalesce c (rightRay C r₁ r₂ ξ n) → ¬ Coalesce c (leftRay C r₁ r₂ ξ n) →
        ((∀ᶠ k : ℕ in atTop, c k ∈ outerVertices C r₁ r₂ ξ n) ↔
            EndsCCW (rightRay C r₁ r₂ ξ n) (leftRay C r₁ r₂ ξ n) c) ∧
          ((∀ᶠ k : ℕ in atTop, c k ∈ pocketVertices C r₁ r₂ ξ n) ↔
            EndsCCW (rightRay C r₁ r₂ ξ n) c (leftRay C r₁ r₂ ξ n))

/-- Statement of `ae_remoteTail_Ga_mem_outerVertices_level` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F127 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C)
    {p u : Plane} (_ : IsCornerDir μ p u) {a b r₁ r₂ : Slope}
    (_ : a ∈ (supportSet μ p).extremePoints ℝ) (_ : b ∈ (supportSet μ p).extremePoints ℝ)
    (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p) (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b),
    ∀ᵐ ξ ∂(plusMeasure (level C r₁ r₂) P u), ∀ m : ℤ,
      (Set.range (C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0)) ∩ Set.range (pocketLine C r₁ r₂ ξ m)).Finite ∧
        ∀ᶠ k : ℕ in atTop,
          C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0) k ∈ outerVertices C r₁ r₂ ξ m

/-- Statement of `ae_nonempty_meetVertices_level` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F128 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C) {p u : Plane}
    (_ : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (_ : a ∈ (supportSet μ p).extremePoints ℝ)
    (_ : b ∈ (supportSet μ p).extremePoints ℝ) (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b),
    ∀ᵐ ξ ∂(plusMeasure (level C r₁ r₂) P u), ∀ N : ℕ, 1 ≤ N →
      (meetVertices C r₁ r₂ a ξ N).Nonempty

/-- Statement of `ae_defect_le_of_mem_range_canon` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F129 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C) {a r : Slope} (_ : a ∈ slopeSet P) (_ : r ∈ slopeSet P),
    ∀ᵐ ω ∂P, ∀ (x y w : Vertex) (M₀ : ℝ), w ∈ Set.range (C.G a ω x) → w ∈ Set.range (C.G r ω y) →
      |C.B a ω x y - C.B r ω x y| ≤ M₀ → (passageTime ω x w : ℝ) - C.B r ω x w ≤ M₀

/-- Statement of `ae_finite_defect_sublevel_canon` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F130 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C) {a r : Slope} (_ : a ∈ slopeSet P) (_ : r ∈ slopeSet P) (_ : a ≠ r),
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (M₀ : ℝ),
      {w : Vertex | w ∈ Set.range (C.G a ω x) ∧ (passageTime ω x w : ℝ) - C.B r ω x w ≤ M₀}.Finite

/-- Statement of `ae_pigeonhole_meetVertices_level` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F131 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C) {p u : Plane}
    (_ : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (_ : a ∈ (supportSet μ p).extremePoints ℝ)
    (_ : b ∈ (supportSet μ p).extremePoints ℝ) (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b),
    ∀ᵐ ξ ∂(plusMeasure (level C r₁ r₂) P u),
      (∃ z ∈ Set.range (C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0)),
        ∃ᶠ N : ℕ in atTop, z ∈ Set.range (leftRay C r₁ r₂ ξ (-(N : ℤ)))) ∨
      (∃ z ∈ Set.range (C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0)),
        ∃ᶠ N : ℕ in atTop, z ∈ Set.range (rightRay C r₁ r₂ ξ (-(N : ℤ))))

/-- Statement of `false_of_two_interior_slopes` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F132 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C) {p u : Plane}
    (_ : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (_ : a ∈ (supportSet μ p).extremePoints ℝ)
    (_ : b ∈ (supportSet μ p).extremePoints ℝ) (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b),
    False

/-- Statement of `subsingleton_slopeSet_inter_supportInterior` (`Obligations/OneCornerPocket.lean`). -/
abbrev Stmt.F133 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {p : Plane} (_ : IsCorner μ p),
    (slopeSet P ∩ supportInterior μ p).Subsingleton

end AhlbergHoffman.A2.PartF
