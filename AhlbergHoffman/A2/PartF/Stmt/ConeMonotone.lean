/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.Infra.Planar.TreeOrder

/-!
# Statements of `Obligations/ConeMonotone.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/ConeMonotone.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- Statement of `coneSeparation` (`Obligations/ConeMonotone.lean`). -/
abbrev Stmt.F250 : Prop :=
  ∀ {H₀ : ℝ} (_ : 1 ≤ H₀) {x y : Vertex} (_ : y.2 = x.2)
    (_ : (ell H₀ : ℤ) ≤ y.1 - x.1),
    Qplus y H₀ ∩ Qminus x H₀ = ∅ ∧ (Qplus y H₀ ∪ Qminus y H₀) ∩ boxK 1 x = ∅

/-- Statement of `ae_upsilon_isLine_and_confined` (`Obligations/ConeMonotone.lean`). -/
abbrev Stmt.F251 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ H : ℝ, coneHeight C J ω x ≤ (H : EReal) → ∀ q₂ ∈ Q ∩ J.arc μ,
      C.G (-J.ρl) ω x ≠ C.G q₂ ω x ∧ Planar.TreeLike (C.G (-J.ρl) ω x) (C.G q₂ ω x) ∧
      Planar.IsLine Planar.squareLattice (Planar.lineOfRays (C.G (-J.ρl) ω x) (C.G q₂ ω x)) ∧
      range (Planar.lineOfRays (C.G (-J.ρl) ω x) (C.G q₂ ω x)) ⊆ Qminus x H ∪ Qplus x H

/-- Statement of `ae_upsilon_sides` (`Obligations/ConeMonotone.lean`). -/
abbrev Stmt.F252 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, ∀ H₀ : ℝ, 1 ≤ H₀ → ∀ x y : Vertex, y.2 = x.2 → (ell H₀ : ℤ) ≤ y.1 - x.1 →
      coneHeight C J ω x ≤ (H₀ : EReal) → coneHeight C J ω y ≤ (H₀ : EReal) →
      ∀ q₁ ∈ Q ∩ J.arc μ, ∀ q₂ ∈ Q ∩ J.arc μ, Chart.r q₁ < Chart.r q₂ →
        Planar.IsRightOf (Planar.lineOfRays (C.G (-J.ρl) ω x) (C.G q₂ ω x)) y ∧
        (∀ᶠ n in atTop,
          Planar.IsLeftOf (Planar.lineOfRays (C.G (-J.ρl) ω x) (C.G q₂ ω x)) (C.G q₁ ω y n)) ∧
        Disjoint (range (C.G q₁ ω y)) (Qminus x H₀)

/-- Statement of `ae_exists_fork_vertex` (`Obligations/ConeMonotone.lean`). -/
abbrev Stmt.F253 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, ∀ H₀ : ℝ, 1 ≤ H₀ → ∀ x y : Vertex, y.2 = x.2 → (ell H₀ : ℤ) ≤ y.1 - x.1 →
      coneHeight C J ω x ≤ (H₀ : EReal) → coneHeight C J ω y ≤ (H₀ : EReal) →
      ∀ q₁ ∈ Q ∩ J.arc μ, ∀ q₂ ∈ Q ∩ J.arc μ, Chart.r q₁ < Chart.r q₂ →
        ∃ v : Vertex, v ∈ range (C.G q₁ ω y) ∧ v ∈ range (C.G q₂ ω x) ∧
          v ∈ Qplus x H₀ ∧ v ∈ Qplus y H₀ ∧
          (1 / 2 : ℝ) * sJ * ((y.1 : ℝ) - x.1) - H₀ ≤ (v.2 : ℝ) - x.2

/-- Statement of `busemann_sub_eq_bDefect_add` (`Obligations/ConeMonotone.lean`). -/
abbrev Stmt.F254 : Prop :=
  ∀ {ω : Config} {g h : Ray} {b₂ b₁ : Vertex → Vertex → ℝ} {x y v : Vertex}
    (_ : g ∈ rays ω x) (_ : h ∈ rays ω y) (_ : IsBusemann ω g b₂) (_ : IsBusemann ω h b₁)
    (_ : v ∈ range g) (_ : v ∈ range h),
    b₂ x y - b₁ x y = bDefect ω b₁ x v + bDefect ω b₂ y v ∧ 0 ≤ bDefect ω b₁ x v ∧
      0 ≤ bDefect ω b₂ y v

/-- Statement of `ae_coneSeparated_monotone` (`Obligations/ConeMonotone.lean`). -/
abbrev Stmt.F255 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, ∀ H₀ : ℝ, 1 ≤ H₀ → ∀ x y : Vertex, y.2 = x.2 → (ell H₀ : ℤ) ≤ y.1 - x.1 →
      coneHeight C J ω x ≤ (H₀ : EReal) → coneHeight C J ω y ≤ (H₀ : EReal) →
      ∀ q₁ ∈ Q ∩ J.arc μ, ∀ q₂ ∈ Q ∩ J.arc μ, Chart.r q₁ < Chart.r q₂ →
        ∃ v : Vertex, v ∈ range (C.G q₁ ω y) ∧ v ∈ range (C.G q₂ ω x) ∧
          v ∈ Qplus x H₀ ∧ v ∈ Qplus y H₀ ∧
          (1 / 2 : ℝ) * sJ * ((y.1 : ℝ) - x.1) - H₀ ≤ (v.2 : ℝ) - x.2 ∧
          C.B q₂ ω x y - C.B q₁ ω x y =
            bDefect ω (C.B q₁ ω) x v + bDefect ω (C.B q₂ ω) y v ∧
          0 ≤ C.B q₂ ω x y - C.B q₁ ω x y

/-- Statement of `ae_bDefect_eq_zero_of_mem_badSlopes` (`Obligations/ConeMonotone.lean`). -/
abbrev Stmt.F256 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ r ∈ badSlopes μ (slopeSet P) Q ∩ J.int μ, ∀ x y : Vertex,
      O.Bp r ω x y = O.Bm r ω x y ∧ (∀ k, bDefect ω (O.Bm r ω) x (O.Gp r ω x k) = 0) ∧
        ∀ k, bDefect ω (O.Bp r ω) y (O.Gm r ω y k) = 0

/-- Statement of `ae_isFirstVertexAbove_of_oneSided` (`Obligations/ConeMonotone.lean`). -/
abbrev Stmt.F257 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ (x : Vertex) (c : ℝ) (z : Vertex),
      (ρ ∈ accRight μ (slopeSet P) Q J → IsFirstVertexAbove (O.Gp ρ ω x) x c z →
        ∃ δ > 0, ∀ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q → Chart.r q < Chart.r ρ + δ →
          IsFirstVertexAbove (C.G q ω x) x c z) ∧
      (ρ ∈ accLeft μ (slopeSet P) Q J → IsFirstVertexAbove (O.Gm ρ ω x) x c z →
        ∃ δ > 0, ∀ q ∈ Q ∩ J.arc μ, Chart.r ρ - δ < Chart.r q → Chart.r q < Chart.r ρ →
          IsFirstVertexAbove (C.G q ω x) x c z)

/-- Statement of `ae_jumpLowerDefect` (`Obligations/ConeMonotone.lean`). -/
abbrev Stmt.F258 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ H₀ : ℝ, 1 ≤ H₀ → ∀ x y : Vertex, y.2 = x.2 → (ell H₀ : ℤ) ≤ y.1 - x.1 →
      coneHeight C J ω x ≤ (H₀ : EReal) → coneHeight C J ω y ≤ (H₀ : EReal) →
      ∀ ρ ∈ slopeSet P ∩ J.int μ, ∃ z₁ z₂ : Vertex,
        IsFirstVertexAbove (O.Gp ρ ω x) x ((1 / 2 : ℝ) * sJ * ((y.1 : ℝ) - x.1) - H₀) z₁ ∧
        IsFirstVertexAbove (O.Gm ρ ω y) y ((1 / 2 : ℝ) * sJ * ((y.1 : ℝ) - x.1) - H₀) z₂ ∧
        max (bDefect ω (O.Bm ρ ω) x z₁) (bDefect ω (O.Bp ρ ω) y z₂) ≤
          O.Bp ρ ω x y - O.Bm ρ ω x y ∧
        0 ≤ max (bDefect ω (O.Bm ρ ω) x z₁) (bDefect ω (O.Bp ρ ω) y z₂)

end AhlbergHoffman.A2.PartF
