/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Statements of `Obligations/Qbi.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/Qbi.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- Statement: almost surely `Qbi_{x,I,P_*}(ω)` is the set of injective bigeodesics from `x` with prefix
`P_*` whose arms lie in the end intervals `[G_β(x), G_α(x)]` and `[G_{-β}(x), G_{-α}(x)]`. -/
abbrev Stmt.F300 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChartArc μ Q J)
    {α β : Slope} (_ : IsRationalBin μ Q J α β),
    ∀ᵐ ω ∂P, ∀ x : Vertex,
      ¬ Coalesce (C.G β ω x) (C.G J.rStar ω x) ∧ ¬ Coalesce (C.G (-β) ω x) (C.G J.rStar ω x) ∧
      ∀ (pfx : List Vertex), IsSimplePathFrom x pfx → ∀ q : ℤ → Vertex,
        q ∈ Qbi ω x (J.openBin μ α β) pfx ↔
          q 0 = x ∧ Function.Injective q ∧ IsBigeodesic ω q ∧
            PartD.pathPrefix (fun n : ℕ => q n) pfx.length = pfx ∧
            (cutLE C J ω x (C.G β ω x) (fun n : ℕ => q n) ∧ cutLE C J ω x (fun n : ℕ => q n) (C.G α ω x)) ∧
            (cutLE C J ω x (C.G (-β) ω x) (fun n : ℕ => q (-(n : ℤ))) ∧
              cutLE C J ω x (fun n : ℕ => q (-(n : ℤ))) (C.G (-α) ω x))

/-- Statement: for a rational bin `I = (α, β)_J`, almost surely `Qbi_{x,I,P_*}(ω)` is compact for every
vertex `x` and every simple path `P_*` from `x`. -/
abbrev Stmt.F301 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChartArc μ Q J)
    {α β : Slope} (_ : IsRationalBin μ Q J α β),
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (pfx : List Vertex), IsSimplePathFrom x pfx →
      IsCompact (Qbi ω x (J.openBin μ α β) pfx)

/-- Statement: on a Borel full event, the graph of `Qbi_{x,I,P_*}` is Borel. -/
abbrev Stmt.F302 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChartArc μ Q J),
    ∃ Ω₁ : Set Config, MeasurableSet Ω₁ ∧ (∀ᵐ ω ∂P, ω ∈ Ω₁) ∧
      ∀ (x : Vertex) (α β : Slope), IsRationalBin μ Q J α β → ∀ pfx : List Vertex, IsSimplePathFrom x pfx →
        MeasurableSet {p : Config × (ℤ → Vertex) | p.1 ∈ Ω₁ ∧ p.2 ∈ Qbi p.1 x (J.openBin μ α β) pfx}

/-- Statement: on a Borel full event, the event `Qbi_{x,I,P_*}(ω) ≠ ∅` is Borel, also when a fixed edge
or finitely many fixed vertices are prescribed. -/
abbrev Stmt.F303 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChartArc μ Q J),
    ∃ Ω₁ : Set Config, MeasurableSet Ω₁ ∧ (∀ᵐ ω ∂P, ω ∈ Ω₁) ∧
      ∀ (x : Vertex) (α β : Slope), IsRationalBin μ Q J α β → ∀ pfx : List Vertex, IsSimplePathFrom x pfx →
        MeasurableSet {ω | ω ∈ Ω₁ ∧ (Qbi ω x (J.openBin μ α β) pfx).Nonempty} ∧
        (∀ e : Edge, x ∈ (e : Sym2 Vertex) →
          MeasurableSet {ω | ω ∈ Ω₁ ∧ ∃ q ∈ Qbi ω x (J.openBin μ α β) pfx, UsesEdge q e}) ∧
        ∀ (S : Finset ℤ) (w : ℤ → Vertex),
          MeasurableSet {ω | ω ∈ Ω₁ ∧ ∃ q ∈ Qbi ω x (J.openBin μ α β) pfx, ∀ j ∈ S, q j = w j}

/-- Statement: for `ρ ∈ int(J)`, the intersection of `(q₁, q₂)_J ∩ D` over the rational bins around `ρ`
is `{ρ}` if `ρ ∈ D` and empty otherwise. -/
abbrev Stmt.F304 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (_ : IsChartArc μ Q J) {ρ : Slope} (_ : ρ ∈ J.int μ),
    (ρ ∈ slopeSet P →
      {σ | σ ∈ slopeSet P ∧ ∀ q₁ ∈ Q ∩ J.arc μ, ∀ q₂ ∈ Q ∩ J.arc μ,
        Chart.r q₁ < Chart.r ρ → Chart.r ρ < Chart.r q₂ → σ ∈ J.openBin μ q₁ q₂} = {ρ}) ∧
    (ρ ∉ slopeSet P →
      {σ | σ ∈ slopeSet P ∧ ∀ q₁ ∈ Q ∩ J.arc μ, ∀ q₂ ∈ Q ∩ J.arc μ,
        Chart.r q₁ < Chart.r ρ → Chart.r ρ < Chart.r q₂ → σ ∈ J.openBin μ q₁ q₂} = ∅)

/-- Statement: almost surely `ρ ∈ Sbi(x; ω)` iff `Qbi_{x,(q₁,q₂)_J}(ω) ≠ ∅` for every rational bin
`(q₁, q₂)_J` around `ρ`. -/
abbrev Stmt.F305 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChartArc μ Q J),
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), ρ ∈ J.int μ →
      (ρ ∈ bigeoSlopes ω x ↔ ∀ q₁ ∈ Q ∩ J.arc μ, ∀ q₂ ∈ Q ∩ J.arc μ,
        Chart.r q₁ < Chart.r ρ → Chart.r ρ < Chart.r q₂ → (Qbi₀ ω x (J.openBin μ q₁ q₂)).Nonempty)

/-- Statement: on a Borel full event, the set of `(ω, ρ)` with `ρ ∈ int(J) ∩ Sbi(x; ω)` is Borel. -/
abbrev Stmt.F306 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChartArc μ Q J),
    ∃ Ω₁ : Set Config, MeasurableSet Ω₁ ∧ (∀ᵐ ω ∂P, ω ∈ Ω₁) ∧ ∀ x : Vertex,
      MeasurableSet {p : Config × Slope | p.1 ∈ Ω₁ ∧ p.2 ∈ J.int μ ∧ p.2 ∈ bigeoSlopes p.1 x}

end AhlbergHoffman.A2.PartF
