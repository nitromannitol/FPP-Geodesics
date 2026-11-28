/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.IsBigeodesic

/-!
# Statements of `Obligations/SmoothReduction.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/SmoothReduction.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux OneCorner

/-- Statement of `countable_badSlopes` (`Obligations/SmoothReduction.lean`). -/
abbrev Stmt.F134 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q),
    (∀ p : Plane, IsCorner μ p →
        (slopeSet P ∩ supportSet μ p).Finite ∧ (slopeSet P ∩ supportSet μ p).ncard ≤ 3) ∧
      (flatSlopes μ (slopeSet P)).Countable ∧ (cornerSlopes μ (slopeSet P)).Countable ∧
        (badSlopes μ (slopeSet P) Q).Countable

/-- Statement of `exists_diffPoint_of_mem_smoothSlopes` (`Obligations/SmoothReduction.lean`). -/
abbrev Stmt.F135 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} {ρ : Slope}
    (_ : ρ ∈ smoothSlopes μ (slopeSet P) Q),
    ∃ u : Plane, IsSmoothDir μ ρ u ∧ IsDiffPoint μ ((μ.1 u)⁻¹ • u) ∧
      supportSet μ ((μ.1 u)⁻¹ • u) = {ρ}

/-- Statement of `ae_slope_mem_smoothSlopes_of_bigeodesic` (`Obligations/SmoothReduction.lean`). -/
abbrev Stmt.F136 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q),
    ∀ᵐ ω ∂P, ∀ q : ℤ → Vertex, Function.Injective q → IsBigeodesic ω q →
      (∀ ρ : Slope, BusemannLinearTo ω (fun n : ℕ => q n) ρ → ρ ∈ smoothSlopes μ (slopeSet P) Q) ∧
        ∀ ρ : Slope, BusemannLinearTo ω (fun n : ℕ => q (-(n : ℤ))) ρ →
          ρ ∈ smoothSlopes μ (slopeSet P) Q

/-- Statement of `ae_opposite_slope_of_bigeodesic` (`Obligations/SmoothReduction.lean`). -/
abbrev Stmt.F137 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope},
    ∀ᵐ ω ∂P, ∀ q : ℤ → Vertex, Function.Injective q → IsBigeodesic ω q →
      ∀ ρp ρm : Slope, BusemannLinearTo ω (fun n : ℕ => q n) ρp →
        BusemannLinearTo ω (fun n : ℕ => q (-(n : ℤ))) ρm →
        ρp ∈ smoothSlopes μ (slopeSet P) Q → ρm ∈ smoothSlopes μ (slopeSet P) Q →
          ρm = -ρp ∧ ∃ u : Plane, IsSmoothDir μ ρp u ∧ dir (fun n : ℕ => q n) = {u} ∧
            dir (fun n : ℕ => q (-(n : ℤ))) = {-u}

/-- Statement of `ae_bigeodesic_smooth_reduction` (`Obligations/SmoothReduction.lean`). -/
abbrev Stmt.F138 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q),
    ∀ᵐ ω ∂P, ∀ q : ℤ → Vertex, Function.Injective q → IsBigeodesic ω q →
      ∀ ρ : Slope, BusemannLinearTo ω (fun n : ℕ => q n) ρ →
        ρ ∈ smoothSlopes μ (slopeSet P) Q ∧
          (BusemannLinearTo ω (fun n : ℕ => q (-(n : ℤ))) (-ρ) ∧
            ∀ ρ' : Slope, BusemannLinearTo ω (fun n : ℕ => q (-(n : ℤ))) ρ' → ρ' = -ρ) ∧
          -ρ ∈ smoothSlopes μ (slopeSet P) Q ∧
          ∃ u : Plane, IsSmoothDir μ ρ u ∧ IsSmoothDir μ (-ρ) (-u) ∧ dir (fun n : ℕ => q n) = {u} ∧
            dir (fun n : ℕ => q (-(n : ℤ))) = {-u}

end AhlbergHoffman.A2.PartF
