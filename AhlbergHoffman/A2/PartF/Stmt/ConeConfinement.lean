/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Core.Wedge
public import AhlbergHoffman.A2.Core.Metric

/-!
# Statements of `Obligations/ConeConfinement.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/ConeConfinement.lean`,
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

/-- Statement of `chartR_strictMonoOn` (`Obligations/ConeConfinement.lean`). -/
abbrev Stmt.F230 : Prop :=
  ∀ {μ : PlaneNorm} {J : Chart} (_ : J.C1 μ),
    ∀ ρ₁ ∈ J.arc μ, ∀ ρ₂ ∈ J.arc μ,
      ((ρ₁ = J.ρl ∧ ρ₂ ≠ J.ρl) ∨ SlopeCCW ρ₂ ρ₁ J.ρl) → Chart.r ρ₁ < Chart.r ρ₂

/-- Statement of `chartR_homeomorph` (`Obligations/ConeConfinement.lean`). -/
abbrev Stmt.F231 : Prop :=
  ∀ {μ : PlaneNorm} {J : Chart} (_ : IsSupporting μ J.ρl)
    (_ : IsSupporting μ J.ρr) (_ : J.C1 μ),
    ∃ h : J.arc μ ≃ₜ Set.Icc (Chart.r J.ρl) (Chart.r J.ρr),
      ∀ ρ : J.arc μ, ((h ρ : Set.Icc (Chart.r J.ρl) (Chart.r J.ρr)) : ℝ) = Chart.r (ρ : Slope)

/-- Statement of `ae_coneHeight_nonneg_lt_top` (`Obligations/ConeConfinement.lean`). -/
abbrev Stmt.F232 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, ∀ z : Vertex, 0 ≤ coneHeight C J ω z ∧ coneHeight C J ω z < ⊤

/-- Statement of `coneHeight_covariant_measurable` (`Obligations/ConeConfinement.lean`). -/
abbrev Stmt.F233 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    (∀ᵐ ω ∂P, ∀ z : Vertex, coneHeight C J ω z = coneHeight C J (latticeShift z ω) 0) ∧
      ∀ z : Vertex, Measurable fun ω => coneHeight C J ω z

/-- Statement of `ae_ray_mem_wedge_of_label_mem_arc` (`Obligations/ConeConfinement.lean`). -/
abbrev Stmt.F234 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ g ∈ rays ω z, ∀ ρ ∈ slopeSet P ∩ J.arc μ, BusemannLinearTo ω g ρ →
      (cutLE C J ω z (C.G J.ρr ω z) g ∧ cutLE C J ω z g (C.G J.ρl ω z)) ∧
      ∀ (hω : IsMetricConfig ω) (hRm : C.G J.ρr ω z ∈ rays ω z) (hRp : C.G J.ρl ω z ∈ rays ω z)
        (hE : C.G (-J.ρl) ω z ∈ rays ω z)
        (hext : C.G J.ρr ω z = C.G J.ρl ω z ∨
          EndsCCW (C.G J.ρl ω z) (C.G (-J.ρl) ω z) (C.G J.ρr ω z)),
        ∀ k, g k ∈ wedge (C.G J.ρr ω z) (C.G J.ρl ω z) (C.G (-J.ρl) ω z) hω hRm hRp hE hext

/-- Statement of `ae_ray_mem_wedge_of_neg_label_mem_arc` (`Obligations/ConeConfinement.lean`). -/
abbrev Stmt.F235 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ g ∈ rays ω z, ∀ ρ ∈ slopeSet P, -ρ ∈ J.arc μ → BusemannLinearTo ω g ρ →
      (cutLE C J ω z (C.G (-J.ρr) ω z) g ∧ cutLE C J ω z g (C.G (-J.ρl) ω z)) ∧
      ∀ (hω : IsMetricConfig ω) (hRm : C.G (-J.ρr) ω z ∈ rays ω z) (hRp : C.G (-J.ρl) ω z ∈ rays ω z)
        (hE : C.G J.ρl ω z ∈ rays ω z)
        (hext : C.G (-J.ρr) ω z = C.G (-J.ρl) ω z ∨
          EndsCCW (C.G (-J.ρl) ω z) (C.G J.ρl ω z) (C.G (-J.ρr) ω z)),
        ∀ k, g k ∈ wedge (C.G (-J.ρr) ω z) (C.G (-J.ρl) ω z) (C.G J.ρl ω z) hω hRm hRp hE hext

/-- Statement of `ae_wedge_subset_Qplus` (`Obligations/ConeConfinement.lean`). -/
abbrev Stmt.F236 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ H : ℝ, coneHeight C J ω z ≤ (H : EReal) →
      ∀ (hω : IsMetricConfig ω) (hRm : C.G J.ρr ω z ∈ rays ω z) (hRp : C.G J.ρl ω z ∈ rays ω z)
        (hE : C.G (-J.ρl) ω z ∈ rays ω z)
        (hext : C.G J.ρr ω z = C.G J.ρl ω z ∨
          EndsCCW (C.G J.ρl ω z) (C.G (-J.ρl) ω z) (C.G J.ρr ω z)),
        wedge (C.G J.ρr ω z) (C.G J.ρl ω z) (C.G (-J.ρl) ω z) hω hRm hRp hE hext ⊆ Qplus z H

/-- Statement of `ae_wedge_subset_Qminus` (`Obligations/ConeConfinement.lean`). -/
abbrev Stmt.F237 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ H : ℝ, coneHeight C J ω z ≤ (H : EReal) →
      ∀ (hω : IsMetricConfig ω) (hRm : C.G (-J.ρr) ω z ∈ rays ω z) (hRp : C.G (-J.ρl) ω z ∈ rays ω z)
        (hE : C.G J.ρl ω z ∈ rays ω z)
        (hext : C.G (-J.ρr) ω z = C.G (-J.ρl) ω z ∨
          EndsCCW (C.G (-J.ρl) ω z) (C.G J.ρl ω z) (C.G (-J.ρr) ω z)),
        wedge (C.G (-J.ρr) ω z) (C.G (-J.ρl) ω z) (C.G J.ρl ω z) hω hRm hRp hE hext ⊆ Qminus z H

/-- Statement of `ae_ray_mem_Qplus_of_label_mem_arc` (`Obligations/ConeConfinement.lean`). -/
abbrev Stmt.F238 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ H : ℝ, coneHeight C J ω z ≤ (H : EReal) →
      ∀ g ∈ rays ω z, ∀ ρ ∈ slopeSet P ∩ J.arc μ, BusemannLinearTo ω g ρ → ∀ k, g k ∈ Qplus z H

/-- Statement of `ae_ray_mem_Qminus_of_neg_label_mem_arc` (`Obligations/ConeConfinement.lean`). -/
abbrev Stmt.F239 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ H : ℝ, coneHeight C J ω z ≤ (H : EReal) →
      ∀ g ∈ rays ω z, ∀ ρ ∈ slopeSet P, -ρ ∈ J.arc μ → BusemannLinearTo ω g ρ → ∀ k, g k ∈ Qminus z H

end AhlbergHoffman.A2.PartF
