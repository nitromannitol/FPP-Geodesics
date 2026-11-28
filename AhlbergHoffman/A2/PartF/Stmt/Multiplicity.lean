/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartF.Core.Constants
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Statements of `Obligations/Multiplicity.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/Multiplicity.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- Statement of `exists_measurableSet_edgeBinEvent` (`Obligations/Multiplicity.lean`). -/
abbrev Stmt.F330 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ),
    ∃ Ω₁ : Set Config, MeasurableSet Ω₁ ∧ (∀ᵐ ω ∂P, ω ∈ Ω₁) ∧
      ∀ H₀ : ℝ, 1 ≤ H₀ → ∀ e₀ : Edge, (0 : Vertex) ∈ (e₀ : Sym2 Vertex) → ∀ α β : Slope,
        IsRationalBin μ Q J α β → MeasurableSet (Ω₁ ∩ edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ α β))

/-- Statement of `exists_redrawCoupling` (`Obligations/Multiplicity.lean`). -/
abbrev Stmt.F331 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (e₀ : Edge),
    ∃ ν : Measure (Config × Config), IsProbabilityMeasure ν ∧ ν.map Prod.fst = P ∧ ν.map Prod.snd = P ∧
      (∀ᵐ p ∂ν, ∀ f : Edge, f ≠ e₀ → p.1 f = p.2 f) ∧
      (∀ A B : Set Config, MeasurableSet A → MeasurableSet B →
        (ν {p | p.1 ∈ A ∧ p.2 ∈ B}).toReal =
          ∫ ω, condExp (otherEdges e₀) P (A.indicator fun _ => (1 : ℝ)) ω *
            condExp (otherEdges e₀) P (B.indicator fun _ => (1 : ℝ)) ω ∂P) ∧
      ∀ A : Set Config, MeasurableSet A →
        ENNReal.ofReal δ₀ * P A ≤ ν {p | p.1 ∈ A ∧ (p.2 e₀ : ℝ) < t₀ - δ₀}

/-- Statement of `qbi_of_lowering` (`Obligations/Multiplicity.lean`). -/
abbrev Stmt.F332 : Prop :=
  ∀ {ω ω' : Config} {e₀ : Edge} (_ : ∀ f : Edge, f ≠ e₀ → ω f = ω' f)
    (_ : ω e₀ ≤ ω' e₀) {x : Vertex} {I : Set Slope} {pfx : List Vertex} {q : ℤ → Vertex}
    (_ : q ∈ Qbi ω' x I pfx) (_ : UsesEdge q e₀),
    q ∈ Qbi ω x I pfx ∧
      (∀ ρ : Slope, BusemannLinearTo ω (fun n : ℕ => q n) ρ ↔ BusemannLinearTo ω' (fun n : ℕ => q n) ρ) ∧
      (∀ ρ : Slope, BusemannLinearTo ω (fun n : ℕ => q (-(n : ℤ))) ρ ↔
        BusemannLinearTo ω' (fun n : ℕ => q (-(n : ℤ))) ρ)

/-- Statement of `exists_isBinEventFamily_coneHeight` (`Obligations/Multiplicity.lean`). -/
abbrev Stmt.F333 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {α β : Slope} (_ : IsRationalBin μ Q J α β) {H : ℝ} (_ : 1 ≤ H),
    ∃ B : Vertex → Set Config, IsBinEventFamily C J H (J.openBin μ α β) B ∧
      ∀ᵐ ω ∂P, (ω ∈ B 0 ↔ coneHeight C J ω 0 ≤ (H : EReal) ∧
        (bigeoSlopes ω 0 ∩ J.openBin μ α β).Nonempty)

/-- Statement of `coneHeight_le_add_two_of_lowering` (`Obligations/Multiplicity.lean`). -/
abbrev Stmt.F334 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) {α β : Slope} (_ : IsRationalBin μ Q J α β)
    {H₀ : ℝ} (_ : 1 ≤ H₀) {e₀ : Edge} (_ : (0 : Vertex) ∈ (e₀ : Sym2 Vertex))
    {ν : Measure (Config × Config)} (_ : ν.map Prod.fst = P) (_ : ν.map Prod.snd = P)
    (_ : ∀ᵐ p ∂ν, ∀ f : Edge, f ≠ e₀ → p.1 f = p.2 f),
    ∀ᵐ p ∂ν, p.1 ∈ edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ α β) → (p.2 e₀ : ℝ) < t₀ - δ₀ →
      coneHeight C J p.2 0 ≤ ((H₀ + 2 : ℝ) : EReal) ∧ (bigeoSlopes p.2 0 ∩ J.openBin μ α β).Nonempty

/-- Statement of `excess_gt_of_lowering` (`Obligations/Multiplicity.lean`). -/
abbrev Stmt.F335 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) {α β : Slope} (_ : IsRationalBin μ Q J α β)
    {H₀ : ℝ} (_ : 1 ≤ H₀) {e₀ : Edge} (_ : (0 : Vertex) ∈ (e₀ : Sym2 Vertex))
    {B : Vertex → Set Config} (_ : IsBinEventFamily C J (H₀ + 2) (J.openBin μ α β) B)
    (_ : ∀ᵐ ω ∂P, (ω ∈ B 0 ↔ coneHeight C J ω 0 ≤ ((H₀ + 2 : ℝ) : EReal) ∧
      (bigeoSlopes ω 0 ∩ J.openBin μ α β).Nonempty))
    {ν : Measure (Config × Config)} (_ : ν.map Prod.fst = P) (_ : ν.map Prod.snd = P)
    (_ : ∀ᵐ p ∂ν, ∀ f : Edge, f ≠ e₀ → p.1 f = p.2 f),
    ∀ᵐ p ∂ν, p.1 ∈ edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ α β) → (p.2 e₀ : ℝ) < t₀ - δ₀ →
      p.2 ∈ B 0 ∧ (∃ v : ℝ, IsCrossingExcess (H₀ + 2) C α β B 0 p.2 v) ∧
        ∀ v : ℝ, IsCrossingExcess (H₀ + 2) C α β B 0 p.2 v → δ₀ < v

/-- Statement of `mul_measure_edgeBinEvent_le` (`Obligations/Multiplicity.lean`). -/
abbrev Stmt.F336 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) {α β : Slope} (_ : IsRationalBin μ Q J α β)
    {H₀ : ℝ} (_ : 1 ≤ H₀) {e₀ : Edge} (_ : (0 : Vertex) ∈ (e₀ : Sym2 Vertex))
    {B : Vertex → Set Config} (_ : IsBinEventFamily C J (H₀ + 2) (J.openBin μ α β) B)
    (_ : ∀ᵐ ω ∂P, (ω ∈ B 0 ↔ coneHeight C J ω 0 ≤ ((H₀ + 2 : ℝ) : EReal) ∧
      (bigeoSlopes ω 0 ∩ J.openBin μ α β).Nonempty))
    {X₀ : Config → ℝ} (_ : Measurable X₀)
    (_ : ∀ᵐ ω ∂P, IsCrossingExcess (H₀ + 2) C α β B 0 ω (X₀ ω)),
    ENNReal.ofReal δ₀ * P (edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ α β)) ≤ P (B 0 ∩ {ω | δ₀ < X₀ ω})

/-- Statement of `measure_edgeBinEvent_le` (`Obligations/Multiplicity.lean`). -/
abbrev Stmt.F337 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) {α β : Slope} (_ : IsRationalBin μ Q J α β)
    {H₀ : ℝ} (_ : 1 ≤ H₀) {e₀ : Edge} (_ : (0 : Vertex) ∈ (e₀ : Sym2 Vertex)),
    P (edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ α β)) ≤
      ENNReal.ofReal ((ell (H₀ + 2) : ℝ) * (Chart.r β - Chart.r α) / δ₀ ^ 2)

/-- Statement of `ae_heavyEdgeCount_eq_iSup` (`Obligations/Multiplicity.lean`). -/
abbrev Stmt.F338 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) {H₀ : ℝ} (_ : 1 ≤ H₀) {e₀ : Edge}
    (_ : (0 : Vertex) ∈ (e₀ : Sym2 Vertex)) {qs : ℕ → Slope} (_ : range qs = Q ∩ J.arc μ)
    (_ : qs 0 = J.ρl) (_ : qs 1 = J.ρr),
    ∀ᵐ ω ∂P, heavyEdgeCount μ C J t₀ H₀ e₀ ω =
      ⨆ j : ℕ, (heavyConeEvent C J t₀ H₀ e₀).indicator (fun ω' : Config =>
        (({ab : Slope × Slope | ab.1 ∈ qs '' Iio j ∧ ab.2 ∈ qs '' Iio j ∧ Chart.r ab.1 < Chart.r ab.2 ∧
            (∀ c ∈ qs '' Iio j, ¬ (Chart.r ab.1 < Chart.r c ∧ Chart.r c < Chart.r ab.2)) ∧
            ∃ q ∈ Qbi₀ ω' 0 (J.openBin μ ab.1 ab.2), UsesEdge q e₀}.encard : ℕ∞) : ℝ≥0∞)) ω

/-- Statement of `lintegral_heavyEdgeCount_le` (`Obligations/Multiplicity.lean`). -/
abbrev Stmt.F339 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) {H₀ : ℝ} (_ : 1 ≤ H₀) {e₀ : Edge}
    (_ : (0 : Vertex) ∈ (e₀ : Sym2 Vertex)),
    ∫⁻ ω, heavyEdgeCount μ C J t₀ H₀ e₀ ω ∂P ≤
      ENNReal.ofReal ((ell (H₀ + 2) : ℝ) * (Chart.r J.ρr - Chart.r J.ρl) / δ₀ ^ 2)

/-- Statement of `ae_finite_slopesThroughEdge` (`Obligations/Multiplicity.lean`). -/
abbrev Stmt.F340 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ),
    ∀ᵐ ω ∂P, ∀ e : Edge, t₀ < (ω e : ℝ) → (slopesThroughEdge μ J ω e).Finite

/-- Statement of `ae_finite_bigeoSlopes_inter_int` (`Obligations/Multiplicity.lean`). -/
abbrev Stmt.F341 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, (∀ x : Vertex, (bigeoSlopes ω x ∩ J.int μ).Finite) ∧
      (bigeoSlopesAll ω ∩ J.int μ).Countable

/-- Statement of `finite_vertex_slope_multiplicity` (`Obligations/Multiplicity.lean`). -/
abbrev Stmt.F342 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ),
    (∀ H₀ : ℝ, 1 ≤ H₀ → ∀ e₀ : Edge, (0 : Vertex) ∈ (e₀ : Sym2 Vertex) →
      ∫⁻ ω, heavyEdgeCount μ C J t₀ H₀ e₀ ω ∂P ≤
          ENNReal.ofReal ((ell (H₀ + 2) : ℝ) * (Chart.r J.ρr - Chart.r J.ρl) / δ₀ ^ 2) ∧
        ∫⁻ ω, heavyEdgeCount μ C J t₀ H₀ e₀ ω ∂P < ∞) ∧
    ∀ᵐ ω ∂P, (∀ x : Vertex, (bigeoSlopes ω x ∩ J.int μ).Finite) ∧
      (bigeoSlopesAll ω ∩ J.int μ).Countable

end AhlbergHoffman.A2.PartF
