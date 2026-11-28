/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartF.Core.Constants
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Statements of `Obligations/TwoSided.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/TwoSided.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- Statement of `two_sided_infinite` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F430 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ),
    ∀ᵐ ω ∂P, (∀ x : Vertex, (bigeoSlopes ω x ∩ J.int μ).Finite) ∧
      ∀ H₀ : ℕ, 1 ≤ H₀ → ∀ x : Vertex, ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x →
        ∀ ρ ∈ heavyBigeoSlopes μ J t₀ ω x,
          {y | y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ ω ∧ x.1 < y.1}.Infinite ∧
          {y | y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ ω ∧ y.1 < x.1}.Infinite

/-- Statement of `two_sided_of_forall_not_Eright_Eleft` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F431 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (Er El : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (_ : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (_ : ∀ J C H₀ x α β, El J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ y.1 < x.1}),
    ∀ᵐ ω ∂P, (∀ H₀ : ℕ, 1 ≤ H₀ → ∀ (x : Vertex) (α β : Slope), IsRationalBin μ Q J α β →
        ω ∉ Er J C H₀ x α β ∧ ω ∉ El J C H₀ x α β) →
      ∀ H₀ : ℕ, 1 ≤ H₀ → ∀ x : Vertex, ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x →
        ∀ ρ ∈ heavyBigeoSlopes μ J t₀ ω x,
          {y | y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ ω ∧ x.1 < y.1}.Infinite ∧
          {y | y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ ω ∧ y.1 < x.1}.Infinite

/-- Statement of `Eright_Eleft_latticeShift` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F432 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (Er El : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (_ : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (_ : ∀ J C H₀ x α β, El J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ y.1 < x.1}),
    ∀ᵐ ω ∂P, ∀ H₀ : ℕ, 1 ≤ H₀ → ∀ (x : Vertex) (α β : Slope), IsRationalBin μ Q J α β →
      (ω ∈ Er J C H₀ x α β ↔ latticeShift x ω ∈ Er J C H₀ 0 α β) ∧
      (ω ∈ El J C H₀ x α β ↔ latticeShift x ω ∈ El J C H₀ 0 α β)

/-- Statement of `exists_crossingExcess_family` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F434 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (Bfam : ℝ → Set Slope → Vertex → Set Config)
    (_ : ∀ H₀ I y, Bfam H₀ I y = {ω | ω ∈ heavyEventA μ C J t₀ H₀ y ∧
      (heavyBigeoSlopes μ J t₀ ω y ∩ I).Nonempty})
    (H₀ : ℕ) (_ : 1 ≤ H₀),
    ∃ X : Slope → Slope → Config → ℝ, ∀ α β : Slope, IsRationalBin μ Q J α β →
      Measurable (X α β) ∧
      (∀ᵐ ω ∂P, 0 ≤ X α β ω ∧
        IsCrossingExcess (H₀ : ℝ) C α β (Bfam (H₀ : ℝ) (J.openBin μ α β)) 0 ω (X α β ω)) ∧
      ∫⁻ ω, ENNReal.ofReal (X α β ω) ∂P ≤
        ENNReal.ofReal ((ell (H₀ : ℝ) : ℝ) * (Chart.r β - Chart.r α))

/-- Statement of `iInter_cutBins_eq_singleton` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F435 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (_ : IsChart P μ Q J) {α₀ β₀ : Slope} (_ : IsRationalBin μ Q J α₀ β₀)
    (qs : ℕ → Slope) (_ : Set.range qs = Q ∩ J.closedBin μ α₀ β₀) (_ : qs 0 = α₀) (_ : qs 1 = β₀),
    ∀ᵐ ω ∂P, ∀ ρ₀ ∈ bigeoSlopesAll ω, ρ₀ ∈ J.openBin μ α₀ β₀ →
      (∀ j : ℕ, ∃! p : Slope × Slope,
        (∃ a < j + 2, ∃ b < j + 2, qs a = p.1 ∧ qs b = p.2 ∧ Chart.r p.1 < Chart.r p.2 ∧
          ∀ i < j + 2, ¬ (Chart.r p.1 < Chart.r (qs i) ∧ Chart.r (qs i) < Chart.r p.2)) ∧
        ρ₀ ∈ J.openBin μ p.1 p.2) ∧
      ∀ α' β' : ℕ → Slope,
        (∀ j : ℕ, (∃ a < j + 2, ∃ b < j + 2, qs a = α' j ∧ qs b = β' j ∧ Chart.r (α' j) < Chart.r (β' j) ∧
          ∀ i < j + 2, ¬ (Chart.r (α' j) < Chart.r (qs i) ∧ Chart.r (qs i) < Chart.r (β' j))) ∧
          ρ₀ ∈ J.openBin μ (α' j) (β' j)) →
        (⋂ j : ℕ, J.openBin μ (α' j) (β' j)) = {ρ₀}

/-- Statement of `tendsto_firstReturn_of_Eright` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F436 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (Bfam : ℝ → Set Slope → Vertex → Set Config)
    (_ : ∀ H₀ I y, Bfam H₀ I y = {ω | ω ∈ heavyEventA μ C J t₀ H₀ y ∧
      (heavyBigeoSlopes μ J t₀ ω y ∩ I).Nonempty})
    (H₀ : ℕ) (_ : 1 ≤ H₀) {α₀ β₀ : Slope} (_ : IsRationalBin μ Q J α₀ β₀)
    (qs : ℕ → Slope) (_ : Set.range qs = Q ∩ J.closedBin μ α₀ β₀) (_ : qs 0 = α₀) (_ : qs 1 = β₀),
    ∀ᵐ ω ∂P, ∀ ρ₀ : Slope, ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) 0 →
      bigeoSlopes ω 0 ∩ J.openBin μ α₀ β₀ = {ρ₀} → ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω 0 →
      (∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ₀ ω, ¬ (0 : ℤ) < y.1) →
      ∀ α' β' : ℕ → Slope,
        (∀ j : ℕ, (∃ a < j + 2, ∃ b < j + 2, qs a = α' j ∧ qs b = β' j ∧ Chart.r (α' j) < Chart.r (β' j) ∧
          ∀ i < j + 2, ¬ (Chart.r (α' j) < Chart.r (qs i) ∧ Chart.r (qs i) < Chart.r (β' j))) ∧
          ρ₀ ∈ J.openBin μ (α' j) (β' j)) →
        (∀ j : ℕ, ∃ y : Vertex,
          IsFirstReturn (H₀ : ℝ) (Bfam (H₀ : ℝ) (J.openBin μ (α' j) (β' j))) 0 ω y) ∧
        ∀ y : ℕ → Vertex,
          (∀ j : ℕ, IsFirstReturn (H₀ : ℝ) (Bfam (H₀ : ℝ) (J.openBin μ (α' j) (β' j))) 0 ω (y j)) →
            Tendsto (fun j => (y j).1) atTop atTop

/-- Statement of `detourCost_le_crossingSum` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F437 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (Bfam : ℝ → Set Slope → Vertex → Set Config)
    (_ : ∀ H₀ I y, Bfam H₀ I y = {ω | ω ∈ heavyEventA μ C J t₀ H₀ y ∧
      (heavyBigeoSlopes μ J t₀ ω y ∩ I).Nonempty})
    (H₀ : ℕ) (_ : 1 ≤ H₀) {α β : Slope} (_ : IsRationalBin μ Q J α β) (m : ℕ) (hm : 0 < m),
    ∀ᵐ ω ∂P, ∀ y : Vertex, ω ∈ Bfam (H₀ : ℝ) (J.openBin μ α β) 0 →
      IsFirstReturn (H₀ : ℝ) (Bfam (H₀ : ℝ) (J.openBin μ α β)) 0 ω y →
      (⌈(2 * (H₀ : ℝ) + 2 * m) / sJ⌉ + 2 < y.1) →
      ∀ (q : ℤ → Vertex) (hq : q ∈ Qbi₀ ω 0 (J.openBin μ α β)),
        detourCost ω q (Qbi.isBigeodesic hq) 0 m hm ≤ ((crossingSum C α β ω 0 y : ℝ) : EReal)

/-- Statement of `lintegral_sup_detourInfty_le` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F438 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (Er _ : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (_ : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (Bfam : ℝ → Set Slope → Vertex → Set Config)
    (_ : ∀ H₀ I y, Bfam H₀ I y = {ω | ω ∈ heavyEventA μ C J t₀ H₀ y ∧
      (heavyBigeoSlopes μ J t₀ ω y ∩ I).Nonempty})
    (H₀ : ℕ) (_ : 1 ≤ H₀) {α₀ β₀ : Slope} (_ : IsRationalBin μ Q J α₀ β₀)
    (qs : ℕ → Slope) (_ : Set.range qs = Q ∩ J.closedBin μ α₀ β₀) (_ : qs 0 = α₀) (_ : qs 1 = β₀)
    (X : Slope → Slope → Config → ℝ)
    (_ : ∀ α β : Slope, IsRationalBin μ Q J α β →
      Measurable (X α β) ∧
      (∀ᵐ ω ∂P, 0 ≤ X α β ω ∧
        IsCrossingExcess (H₀ : ℝ) C α β (Bfam (H₀ : ℝ) (J.openBin μ α β)) 0 ω (X α β ω)) ∧
      ∫⁻ ω, ENNReal.ofReal (X α β ω) ∂P ≤
        ENNReal.ofReal ((ell (H₀ : ℝ) : ℝ) * (Chart.r β - Chart.r α))),
    (∫⁻ ω, (Er J C H₀ 0 α₀ β₀).indicator
        (fun ω => (⨆ (q : ℤ → Vertex) (hq : q ∈ Qbi₀ ω 0 (J.openBin μ α₀ β₀)),
          detourInfty ω q (Qbi.isBigeodesic hq) 0 : EReal).toENNReal) ω ∂P) ≤
      ENNReal.ofReal ((ell (H₀ : ℝ) : ℝ) * (Chart.r β₀ - Chart.r α₀)) ∧
    ∀ᵐ ω ∂P, ω ∈ Er J C H₀ 0 α₀ β₀ →
      (⨆ (q : ℤ → Vertex) (hq : q ∈ Qbi₀ ω 0 (J.openBin μ α₀ β₀)),
        detourInfty ω q (Qbi.isBigeodesic hq) 0 : EReal) < ⊤

/-- Statement of `measure_Eright_eq_zero` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F439 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (Er _ : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (_ : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (H₀ : ℕ) (_ : 1 ≤ H₀) {α₀ β₀ : Slope} (_ : IsRationalBin μ Q J α₀ β₀),
    P (Er J C H₀ 0 α₀ β₀) = 0

/-- Statement of `reflect_isBigeodesic_busemannLinearTo_iff` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F458 : Prop :=
  ∀ (Hv : Vertex → Vertex) (_ : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (_ : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (_ : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (_ : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u)))) (ω : Config),
    (∀ x y : Vertex, passageTime (Hc ω) (Hv x) (Hv y) = passageTime ω x y) ∧
      (∀ (g : Ray) (x : Vertex), Hr g ∈ rays (Hc ω) (Hv x) ↔ g ∈ rays ω x) ∧
      (∀ q : ℤ → Vertex, IsBigeodesic (Hc ω) (fun n => Hv (q n)) ↔ IsBigeodesic ω q) ∧
      (∀ (g : Ray) (B : Vertex → Vertex → ℝ),
        IsBusemann (Hc ω) (Hr g) (fun x y => B (Hv x) (Hv y)) ↔ IsBusemann ω g B) ∧
      ∀ (g : Ray) (ρ : Slope), BusemannLinearTo (Hc ω) (Hr g) (Hs ρ) ↔ BusemannLinearTo ω g ρ

/-- Statement of `reflect_slope_correspondence` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F459 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {J : Chart}
    (Hs : Slope → Slope)
    (_ : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (_ : J'.ρl = Hs J.ρr) (_ : J'.ρr = Hs J.ρl),
    (∀ ρ, Hs (Hs ρ) = ρ) ∧ (∀ ρ, Hs (-ρ) = -Hs ρ) ∧ (∀ ρ, Chart.r (Hs ρ) = -Chart.r ρ) ∧
      (∀ ρ, IsSupporting μ (Hs ρ) ↔ IsSupporting μ ρ) ∧
      (∀ a b c, SlopeCCW (Hs a) (Hs b) (Hs c) ↔ SlopeCCW c b a) ∧
      (∀ q ∈ Q, Hs q ∈ Q) ∧ (∀ ρ ∈ slopeSet P, Hs ρ ∈ slopeSet P) ∧
      (∀ ρ, ρ ∈ J'.arc μ ↔ Hs ρ ∈ J.arc μ) ∧ (∀ ρ, ρ ∈ J'.int μ ↔ Hs ρ ∈ J.int μ) ∧
      ∀ α β ρ, ρ ∈ J'.openBin μ (Hs β) (Hs α) ↔ Hs ρ ∈ J.openBin μ α β

/-- Statement of `isChart_reflected` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F460 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (_ : IsChart P μ Q J)
    (Hs : Slope → Slope)
    (_ : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (_ : J'.ρl = Hs J.ρr) (_ : J'.ρr = Hs J.ρl)
    {α β : Slope} (_ : IsRationalBin μ Q J α β),
    IsChart P μ Q J' ∧ IsRationalBin μ Q J' (Hs β) (Hs α)

/-- Statement of `isCanonicalFamily_reflected` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F461 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C)
    (Hv : Vertex → Vertex) (_ : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (_ : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (_ : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (_ : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x))),
    ∀ r ∈ slopeSet P, IsCanonicalFamily P (C'.G r) r

/-- Statement of `ae_isBusemann_reflected` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F462 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C)
    (Hv : Vertex → Vertex) (_ : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (_ : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (_ : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (_ : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (_ : ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y)),
    ∀ r ∈ slopeSet P, ∀ᵐ ω ∂P, ∀ x : Vertex, IsBusemann ω (C'.G r ω x) (C'.B r ω)

/-- Statement of `reflected_heavy_objects_iff` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F463 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} {J : Chart} {t₀ δ₀ γ : ℝ}
    (_ : IsA2Constants P t₀ δ₀ γ)
    (Hv : Vertex → Vertex) (_ : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (_ : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (_ : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (_ : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (J' : Chart) (_ : J'.ρl = Hs J.ρr) (_ : J'.ρr = Hs J.ρl) (ω : Config) (x : Vertex),
    (∀ u : Vertex, coneHeight C' J' ω u = coneHeight C J (Hc ω) (Hv u)) ∧
      (∀ ρ : Slope, ρ ∈ heavyBigeoSlopes μ J' t₀ ω x ↔ Hs ρ ∈ heavyBigeoSlopes μ J t₀ (Hc ω) (Hv x)) ∧
      (∀ H₀ : ℝ, ω ∈ heavyEventA μ C' J' t₀ H₀ x ↔ Hc ω ∈ heavyEventA μ C J t₀ H₀ (Hv x)) ∧
      ∀ (H₀ : ℝ) (ρ : Slope) (y : Vertex), y ∈ horizontalSet μ C' J' t₀ H₀ x ρ ω ↔
        Hv y ∈ horizontalSet μ C J t₀ H₀ (Hv x) (Hs ρ) (Hc ω)

/-- Statement of `Er_reflected_eq_preimage_El` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F464 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} {J : Chart} {t₀ δ₀ γ : ℝ}
    (_ : IsA2Constants P t₀ δ₀ γ)
    (Hv : Vertex → Vertex) (_ : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (_ : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (_ : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (_ : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (J' : Chart) (_ : J'.ρl = Hs J.ρr) (_ : J'.ρr = Hs J.ρl)
    (Er El : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (_ : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (_ : ∀ J C H₀ x α β, El J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ y.1 < x.1})
    {α β : Slope} (H₀ : ℕ),
    Er J' C' H₀ 0 (Hs β) (Hs α) = Hc ⁻¹' El J C H₀ 0 α β

/-- Statement of `exists_reflected_chart` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F440 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (Er El : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (_ : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (_ : ∀ J C H₀ x α β, El J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ y.1 < x.1})
    {α β : Slope} (_ : IsRationalBin μ Q J α β),
    ∃ (J' : Chart) (C' : Canon) (α' β' : Slope), IsChart P μ Q J' ∧ IsCanon P C' ∧
      IsRationalBin μ Q J' α' β' ∧
      ∀ H₀ : ℕ, 1 ≤ H₀ → P (El J C H₀ 0 α β) = P (Er J' C' H₀ 0 α' β')

/-- Statement of `measure_Eleft_eq_zero` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F441 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (Er El : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (_ : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (_ : ∀ J C H₀ x α β, El J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ y.1 < x.1})
    (H₀ : ℕ) (_ : 1 ≤ H₀) {α β : Slope} (_ : IsRationalBin μ Q J α β),
    P (El J C H₀ 0 α β) = 0

/-- Statement of `ae_notMem_Eright_Eleft` (`Obligations/TwoSided.lean`). -/
abbrev Stmt.F442 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (Er El : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config)
    (_ : ∀ J C H₀ x α β, Er J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1})
    (_ : ∀ J C H₀ x α β, El J C H₀ x α β = {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧ ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ y.1 < x.1}),
    ∀ᵐ ω ∂P, ∀ H₀ : ℕ, 1 ≤ H₀ → ∀ (x : Vertex) (α β : Slope), IsRationalBin μ Q J α β →
      ω ∉ Er J C H₀ x α β ∧ ω ∉ El J C H₀ x α β

end AhlbergHoffman.A2.PartF
