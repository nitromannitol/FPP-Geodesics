/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.Statements.IsBigeodesic

/-!
# Statements of `Obligations/Chart.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/Chart.lean`,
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

/-- Statement: under A2, if a bigeodesic exists with positive probability, then a bigeodesic
exists almost surely. -/
abbrev Stmt.F200 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P)
    (_ : 0 < P {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g}),
    ∀ᵐ ω ∂P, ω ∈ {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g}

/-- Statement: under A2 there is a slope net `Q`: a countable dense subset of `D = slopeSet P` that
contains the endpoints of every gap and is closed under the quarter turn and the reflection. -/
abbrev Stmt.F201 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P),
    ∃ Q : Set Slope, IsSlopeNet (slopeSet P) Q

/-- Statement: under A2 there are canonical data `C` with `IsCanon P C`. -/
abbrev Stmt.F202 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P),
    ∃ C : Canon, IsCanon P C

/-- Statement: almost surely, for every vertex `x`, the realized bigeodesic slopes `Sbi(x; ω)` are
smooth slopes. -/
abbrev Stmt.F203 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q),
    ∀ᵐ ω ∂P, ∀ x : Vertex, bigeoSlopes ω x ⊆ smoothSlopes μ (slopeSet P) Q

/-- Statement: every smooth slope `ρ₀` lies in the interior of an arc `J = [ρ_ℓ, ρ_r]` with distinct
supporting endpoints in `Q` whose contact directions lie in an open angular arc of width less than `π/9`. -/
abbrev Stmt.F204 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {ρ₀ : Slope} (_ : ρ₀ ∈ smoothSlopes μ (slopeSet P) Q),
    ∃ J : Chart, J.ρl ∈ Q ∧ J.ρr ∈ Q ∧ J.ρl ≠ J.ρr ∧ IsSupporting μ J.ρl ∧ IsSupporting μ J.ρr ∧
      ρ₀ ∈ J.int μ ∧
      ∃ c : Plane, ‖c‖ = 1 ∧ ∃ w : ℝ, w < Real.pi / 9 ∧
        ∀ ρ ∈ J.arc μ, ∀ d ∈ contactArc μ ρ, InnerProductGeometry.angle d c < w / 2

/-- Statement: if a bigeodesic exists almost surely, there is such a narrow arc `J` with
`P(Sbi(ω) ∩ int(J) ≠ ∅) > 0`. -/
abbrev Stmt.F205 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    (_ : ∀ᵐ ω ∂P, ω ∈ {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g}),
    ∃ J : Chart, J.ρl ∈ Q ∧ J.ρr ∈ Q ∧ J.ρl ≠ J.ρr ∧ IsSupporting μ J.ρl ∧ IsSupporting μ J.ρr ∧
      (∃ c : Plane, ‖c‖ = 1 ∧ ∃ w : ℝ, w < Real.pi / 9 ∧
        ∀ ρ ∈ J.arc μ, ∀ d ∈ contactArc μ ρ, InnerProductGeometry.angle d c < w / 2) ∧
      0 < P {ω : Config | ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ}

/-- Statement: for a chart arc `J`, the event `{∃ x, ∃ ρ ∈ Sbi(x; ω), ρ ∈ int(J)}` is
null-measurable. -/
abbrev Stmt.F223 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {J : Chart} (_ : IsChartArc μ Q J),
    NullMeasurableSet {ω : Config | ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ} P

/-- Statement: for a chart arc `J`, if `P(Sbi(ω) ∩ int(J) ≠ ∅) > 0`, then `Sbi(ω) ∩ int(J) ≠ ∅`
almost surely. -/
abbrev Stmt.F206 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {J : Chart} (_ : IsChartArc μ Q J)
    (_ : 0 < P {ω : Config | ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ}),
    ∀ᵐ ω ∂P, ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ

/-- Statement: a narrow arc `J` with supporting endpoints in `Q` gives a chart arc `J'` (obtained from `J`
by quarter turns) with `P(Sbi(ω) ∩ int(J') ≠ ∅) = P(Sbi(ω) ∩ int(J) ≠ ∅)`. -/
abbrev Stmt.F207 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q) {J : Chart}
    (_ : J.ρl ∈ Q) (_ : J.ρr ∈ Q) (_ : J.ρl ≠ J.ρr) (_ : IsSupporting μ J.ρl) (_ : IsSupporting μ J.ρr)
    (_ : ∃ c : Plane, ‖c‖ = 1 ∧ ∃ w : ℝ, w < Real.pi / 9 ∧
      ∀ ρ ∈ J.arc μ, ∀ d ∈ contactArc μ ρ, InnerProductGeometry.angle d c < w / 2),
    ∃ J' : Chart, IsChartArc μ Q J' ∧
      P {ω : Config | ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J'.int μ} =
        P {ω : Config | ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ}

/-- Statement: for a chart arc `J`, the reference slope `r_⋆` lies in `Q`, and its contact directions
are at angle at least `7π/18` from `S_ρ` and from `-S_ρ` for every `ρ ∈ J`. -/
abbrev Stmt.F208 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q) {J : Chart}
    (_ : IsChartArc μ Q J),
    J.rStar ∈ Q ∧ ∀ ρ ∈ J.arc μ, ∀ d ∈ contactArc μ J.rStar, ∀ d' ∈ contactArc μ ρ,
      7 * Real.pi / 18 ≤ InnerProductGeometry.angle d d' ∧ 7 * Real.pi / 18 ≤ InnerProductGeometry.angle d (-d')

/-- Statement: under A2, if a bigeodesic exists almost surely, there is a chart `J` with
`IsChart P μ Q J`. -/
abbrev Stmt.F209 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    (_ : ∀ᵐ ω ∂P, ω ∈ {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g}),
    ∃ J : Chart, IsChart P μ Q J

end AhlbergHoffman.A2.PartF
