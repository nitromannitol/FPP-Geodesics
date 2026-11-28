/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.Statements.Rays

/-!
# Statements of `Obligations/OneSidedLimits.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/OneSidedLimits.lean`,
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

/-- Statement of `cutOrder_chain` (`Obligations/OneSidedLimits.lean`). -/
abbrev Stmt.F210 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChartArc μ Q J),
    ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ α ∈ Q ∩ J.arc μ, ∀ β ∈ Q ∩ J.arc μ, Chart.r α < Chart.r β →
      cutLT C J ω x (C.G J.rStar ω x) (C.G J.ρr ω x) ∧
      cutLE C J ω x (C.G J.ρr ω x) (C.G β ω x) ∧
      cutLT C J ω x (C.G β ω x) (C.G α ω x) ∧
      cutLE C J ω x (C.G α ω x) (C.G J.ρl ω x) ∧
      cutLT C J ω x (C.G J.ρl ω x) (C.G (-J.ρr) ω x) ∧
      cutLE C J ω x (C.G (-J.ρr) ω x) (C.G (-β) ω x) ∧
      cutLT C J ω x (C.G (-β) ω x) (C.G (-α) ω x) ∧
      cutLE C J ω x (C.G (-α) ω x) (C.G (-J.ρl) ω x)

/-- Statement of `cutLE_iff_label_mem_closedBin` (`Obligations/OneSidedLimits.lean`). -/
abbrev Stmt.F211 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChartArc μ Q J),
    ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ α ∈ Q ∩ J.arc μ, ∀ β ∈ Q ∩ J.arc μ, Chart.r α < Chart.r β →
      ∀ g ∈ rays ω x,
        (cutLE C J ω x (C.G β ω x) g ∧ cutLE C J ω x g (C.G α ω x)) ↔
          ∃ ρ ∈ slopeSet P ∩ J.closedBin μ α β, BusemannLinearTo ω g ρ

/-- Statement of `cutLE_iff_neg_label_mem_closedBin` (`Obligations/OneSidedLimits.lean`). -/
abbrev Stmt.F212 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChartArc μ Q J),
    ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ α ∈ Q ∩ J.arc μ, ∀ β ∈ Q ∩ J.arc μ, Chart.r α < Chart.r β →
      ∀ g ∈ rays ω x,
        (cutLE C J ω x (C.G (-β) ω x) g ∧ cutLE C J ω x g (C.G (-α) ω x)) ↔
          ∃ ρ ∈ slopeSet P, -ρ ∈ J.closedBin μ α β ∧ BusemannLinearTo ω g ρ

/-- Statement of `accumulation_sets` (`Obligations/OneSidedLimits.lean`). -/
abbrev Stmt.F213 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (_ : IsChartArc μ Q J),
    smoothSlopes μ (slopeSet P) Q ∩ J.int μ ⊆
        accLeft μ (slopeSet P) Q J ∩ accRight μ (slopeSet P) Q J ∧
      (slopeSet P ∩ J.int μ) \ accLeft μ (slopeSet P) Q J ⊆ Q ∩ J.int μ ∧
      (slopeSet P ∩ J.int μ) \ accRight μ (slopeSet P) Q J ⊆ Q ∩ J.int μ

/-- Statement of `measurableSet_accLeft_accRight` (`Obligations/OneSidedLimits.lean`). -/
abbrev Stmt.F214 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (_ : IsChart P μ Q J),
    MeasurableSet (accLeft μ (slopeSet P) Q J) ∧ MeasurableSet (accRight μ (slopeSet P) Q J)

/-- Statement of `ae_tendsto_canonicalRays_oneSided` (`Obligations/OneSidedLimits.lean`). -/
abbrev Stmt.F215 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x : Vertex,
      (ρ ∈ accRight μ (slopeSet P) Q J →
        (∃ g : Ray, Tendsto (fun q => C.G q ω x) (rightFilter μ Q J ρ) (𝓝 g)) ∧
          ∃ g : Ray, Tendsto (fun q => C.G (-q) ω x) (rightFilter μ Q J ρ) (𝓝 g)) ∧
      (ρ ∈ accLeft μ (slopeSet P) Q J →
        (∃ g : Ray, Tendsto (fun q => C.G q ω x) (leftFilter μ Q J ρ) (𝓝 g)) ∧
          ∃ g : Ray, Tendsto (fun q => C.G (-q) ω x) (leftFilter μ Q J ρ) (𝓝 g))

/-- Statement of `ae_tendsto_canonicalCocycles_oneSided` (`Obligations/OneSidedLimits.lean`). -/
abbrev Stmt.F216 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x y : Vertex,
      (ρ ∈ accRight μ (slopeSet P) Q J →
        (∃ b : ℝ, Tendsto (fun q => C.B q ω x y) (rightFilter μ Q J ρ) (𝓝 b)) ∧
          ∃ b : ℝ, Tendsto (fun q => C.B (-q) ω x y) (rightFilter μ Q J ρ) (𝓝 b)) ∧
      (ρ ∈ accLeft μ (slopeSet P) Q J →
        (∃ b : ℝ, Tendsto (fun q => C.B q ω x y) (leftFilter μ Q J ρ) (𝓝 b)) ∧
          ∃ b : ℝ, Tendsto (fun q => C.B (-q) ω x y) (leftFilter μ Q J ρ) (𝓝 b))

/-- Statement of `exists_isOneSided` (`Obligations/OneSidedLimits.lean`). -/
abbrev Stmt.F217 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∃ O : OneSided, IsOneSided P μ Q J C O

/-- Statement of `oneSided_eq_canonical_of_mem_badSlopes` (`Obligations/OneSidedLimits.lean`). -/
abbrev Stmt.F218 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ r ∈ badSlopes μ (slopeSet P) Q ∩ J.int μ, ∀ x y : Vertex,
      O.Gp r ω x = C.G r ω x ∧ O.Gm r ω x = C.G r ω x ∧
      O.Bp r ω x y = C.B r ω x y ∧ O.Bm r ω x y = C.B r ω x y ∧
      O.Gnp r ω x = C.G (-r) ω x ∧ O.Gnm r ω x = C.G (-r) ω x ∧
      O.Bnp r ω x y = C.B (-r) ω x y ∧ O.Bnm r ω x y = C.B (-r) ω x y

/-- Statement of `oneSided_isCalibratedGraph` (`Obligations/OneSidedLimits.lean`). -/
abbrev Stmt.F219 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ,
      ∀ GB ∈ ({(O.Gp ρ ω, O.Bp ρ ω), (O.Gm ρ ω, O.Bm ρ ω), (O.Gnp ρ ω, O.Bnp ρ ω),
          (O.Gnm ρ ω, O.Bnm ρ ω)} : Set ((Vertex → Ray) × (Vertex → Vertex → ℝ))),
        IsCocycle GB.2 ∧ IsDominated ω GB.2 ∧ (∀ x, GB.1 x ∈ rays ω x) ∧
          (∀ x, TightFor ω GB.2 (GB.1 x)) ∧ ∀ x k n, GB.1 (GB.1 x k) n = GB.1 x (k + n)

/-- Statement of `oneSided_eq_min_max_labelRays` (`Obligations/OneSidedLimits.lean`). -/
abbrev Stmt.F220 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x : Vertex,
      (O.Gp ρ ω x ∈ labelRays ω x ρ ∧ ∀ g ∈ labelRays ω x ρ, cutLE C J ω x (O.Gp ρ ω x) g) ∧
      (O.Gm ρ ω x ∈ labelRays ω x ρ ∧ ∀ g ∈ labelRays ω x ρ, cutLE C J ω x g (O.Gm ρ ω x))

/-- Statement of `oneSided_neg_eq_min_max_labelRays` (`Obligations/OneSidedLimits.lean`). -/
abbrev Stmt.F221 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x : Vertex,
      (O.Gnp ρ ω x ∈ labelRays ω x (-ρ) ∧ ∀ g ∈ labelRays ω x (-ρ), cutLE C J ω x (O.Gnp ρ ω x) g) ∧
      (O.Gnm ρ ω x ∈ labelRays ω x (-ρ) ∧ ∀ g ∈ labelRays ω x (-ρ), cutLE C J ω x g (O.Gnm ρ ω x))

/-- Statement of `measurable_oneSided_joint` (`Obligations/OneSidedLimits.lean`). -/
abbrev Stmt.F222 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧ ∀ x y : Vertex,
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Gp (p.2 : Slope) (p.1 : Config) x) ∧
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Gm (p.2 : Slope) (p.1 : Config) x) ∧
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Bp (p.2 : Slope) (p.1 : Config) x y) ∧
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Bm (p.2 : Slope) (p.1 : Config) x y) ∧
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Gnp (p.2 : Slope) (p.1 : Config) x) ∧
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Gnm (p.2 : Slope) (p.1 : Config) x) ∧
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Bnp (p.2 : Slope) (p.1 : Config) x y) ∧
      Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) => O.Bnm (p.2 : Slope) (p.1 : Config) x y)

end AhlbergHoffman.A2.PartF
