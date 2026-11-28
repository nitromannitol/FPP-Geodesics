/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartE.Core.Weight
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Statements of `Obligations/MarkedCrossing.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/MarkedCrossing.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

/-- Statement: a marked current exists: some measure `M` on the marked states satisfies
`IsMarkedCurrent`. -/
abbrev Stmt.F800 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D),
    ∃ M : Measure (MarkedState D), IsMarkedCurrent P μ J O Ms Xb D M

/-- Statement: `Σ_var` is null-measurable for `M`, and the offsets `z_n` and the endpoints `x̃_n^-`,
`x̃_n^+` of the crossed edges are `M_var`-almost everywhere measurable. -/
abbrev Stmt.F801 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D)
    {M : Measure (MarkedState D)} (_ : IsMarkedCurrent P μ J O Ms Xb D M),
    NullMeasurableSet (markedSigma P μ J O Ms Xb D) M ∧
      ∀ n : ℤ, AEMeasurable (fun ξ : MarkedState D => markedZ D ξ n) (markedMeasure P μ J O Ms Xb D M) ∧
        AEMeasurable (fun ξ : MarkedState D => markedXMinus D ξ n) (markedMeasure P μ J O Ms Xb D M) ∧
        AEMeasurable (fun ξ : MarkedState D => markedXPlus D ξ n) (markedMeasure P μ J O Ms Xb D M)

/-- Statement: the environment marginal of `M_var` is at most `24 W_{K₂}(ω) P(dω)`, where `W_{K₂}` is
the total weight of the edges of the box `K₂`; in particular `M_var` is finite. -/
abbrev Stmt.F802 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D)
    {M : Measure (MarkedState D)} (_ : IsMarkedCurrent P μ J O Ms Xb D M),
    Measure.map (fun ξ : MarkedState D => ξ.ω) (markedMeasure P μ J O Ms Xb D M) ≤
        P.withDensity (fun ω => 24 * ENNReal.ofReal (PartE.boxWeight ω 2)) ∧
      ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω 2) ∂P < ⊤ ∧
      markedMeasure P μ J O Ms Xb D M Set.univ ≤ 24 * ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω 2) ∂P

/-- Statement: almost surely, at every state of `Σ_var` the translated-profile law `TransAt` holds at
the cells of the predecessor and of the successor. -/
abbrev Stmt.F803 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D),
    ∀ᵐ ω ∂P, ∀ ξ : MarkedState D, ξ.ω = ω → ξ ∈ markedSigma P μ J O Ms Xb D →
      Cur.TransAt (D.lAt ξ.ρ) (D.bAt ξ.ρ)
        (crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q ω ξ.t ∧
      Cur.TransAt (D.lAt ξ.ρ) (D.bAt ξ.ρ)
        (crossingSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q ω ξ.t

/-- Statement: `M_var`-almost surely `S` maps `Σ_var` into itself with inverse `S⁻¹`. -/
abbrev Stmt.F804 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D)
    {M : Measure (MarkedState D)} (_ : IsMarkedCurrent P μ J O Ms Xb D M),
    ∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), markedStep D ξ ∈ markedSigma P μ J O Ms Xb D ∧ markedBack D ξ ∈ markedSigma P μ J O Ms Xb D ∧
      markedBack D (markedStep D ξ) = ξ ∧ markedStep D (markedBack D ξ) = ξ

/-- Statement: `S` and `S⁻¹` are `M_var`-almost everywhere measurable and preserve `M_var`. -/
abbrev Stmt.F805 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D)
    {M : Measure (MarkedState D)} (_ : IsMarkedCurrent P μ J O Ms Xb D M),
    AEMeasurable (markedStep D) (markedMeasure P μ J O Ms Xb D M) ∧ AEMeasurable (markedBack D) (markedMeasure P μ J O Ms Xb D M) ∧
      Measure.map (markedStep D) (markedMeasure P μ J O Ms Xb D M) = markedMeasure P μ J O Ms Xb D M ∧
      Measure.map (markedBack D) (markedMeasure P μ J O Ms Xb D M) = markedMeasure P μ J O Ms Xb D M

/-- Statement of `ae_markedSideDomain` (`Obligations/MarkedCrossing.lean`). -/
abbrev Stmt.F806 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D),
    ∀ᵐ ω ∂P, ∀ ξ : MarkedState D, ξ.ω = ω → ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω →
      markedSideDomain C J O D true ξ ∧ markedSideDomain C J O D false ξ

/-- Statement: phase confinement: the trajectory of `𝒢_{ρ,t^+}` from a vertex with `a_{ρ,t} > s`
stays in `{a_{ρ,t} > s}`, and that of `𝒢_{ρ,t^-}` from a vertex with `a_{ρ,t} < s` stays in `{a_{ρ,t} < s}`. -/
abbrev Stmt.F807 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D)
    {G : MarkedArrows} (_ : IsMarkedGraph P μ C J O Ms Xb D G),
    ∀ᵐ ω ∂P, ∀ ξ : MarkedState D, ξ.ω = ω → ξ ∈ markedSigma P μ J O Ms Xb D →
      ∀ (hl : (varNodes C J O ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
        (hu : (varNodes C J O ω ξ.ρ ∩ Icc ξ.t (D.L ω ξ.ρ)).Nonempty) (x : Vertex),
      (ξ.s < Profile (D.bAt ξ.ρ) ω ξ.t x → ∀ k : ℕ, ξ.s < Profile (D.bAt ξ.ρ) ω ξ.t
        (markedRay G ω ξ.ρ (tPlus D C J O ω ξ.ρ ξ.t hu) x k)) ∧
      (Profile (D.bAt ξ.ρ) ω ξ.t x < ξ.s → ∀ k : ℕ, Profile (D.bAt ξ.ρ) ω ξ.t
        (markedRay G ω ξ.ρ (tMinus C J O ω ξ.ρ ξ.t hl) x k) < ξ.s)

/-- Statement: almost surely, at every state of `Σ_var`, the crossing sequence is injective and distinct
indices have distinct crossed edges. -/
abbrev Stmt.F808 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D)
    {G : MarkedArrows} (_ : IsMarkedGraph P μ C J O Ms Xb D G),
    ∀ᵐ ω ∂P, ∀ ξ : MarkedState D, ξ.ω = ω → ξ ∈ markedSigma P μ J O Ms Xb D →
      Function.Injective (markedAt D ξ) ∧ ∀ m n : ℤ,
        (markedXMinus D ξ m, markedXPlus D ξ m) = (markedXMinus D ξ n, markedXPlus D ξ n) → m = n

/-- Statement: `M_var`-almost surely `S^j χ` has environment `θ_{z_j(χ)} ω`, and its crossing
sequence and rays are those of `χ` shifted by `j` in the index and by `-z_j(χ)` in space. -/
abbrev Stmt.F809 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D)
    {G : MarkedArrows} (_ : IsMarkedGraph P μ C J O Ms Xb D G)
    {M : Measure (MarkedState D)} (_ : IsMarkedCurrent P μ J O Ms Xb D M),
    ∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), ∀ j : ℤ,
      (markedIter D j ξ).ω = latticeShift (markedZ D ξ j) ξ.ω ∧ (markedIter D j ξ).ρ = ξ.ρ ∧
      (markedIter D j ξ).q = 0 ∧
      ∀ n : ℤ, markedZ D (markedIter D j ξ) n = markedZ D ξ (n + j) - markedZ D ξ j ∧
        markedXMinus D (markedIter D j ξ) n = markedXMinus D ξ (n + j) - markedZ D ξ j ∧
        markedXPlus D (markedIter D j ξ) n = markedXPlus D ξ (n + j) - markedZ D ξ j ∧
        ∀ (σ : Bool) (h : markedSideDomain C J O D σ ξ)
          (h' : markedSideDomain C J O D σ (markedIter D j ξ)) (k : ℕ),
          markedSideRay C J O D G σ (markedIter D j ξ) n h' k =
            markedSideRay C J O D G σ ξ (n + j) h k - markedZ D ξ j

/-- Statement: there is an integrable velocity `V`: `M_var`-almost surely `V(χ)` is the velocity of the
crossing sequence of `χ` and `V(S χ) = V(χ)`, and `∫ V dM_var = ∫ z_1 dM_var`. -/
abbrev Stmt.F810 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D)
    {M : Measure (MarkedState D)} (_ : IsMarkedCurrent P μ J O Ms Xb D M),
    ∃ V : MarkedState D → Plane, AEMeasurable V (markedMeasure P μ J O Ms Xb D M) ∧ Integrable V (markedMeasure P μ J O Ms Xb D M) ∧
      (∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), HasMarkedVelocity D ξ (V ξ)) ∧
      (∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), V (markedStep D ξ) = V ξ) ∧
      ∫ ξ, V ξ ∂(markedMeasure P μ J O Ms Xb D M) = ∫ ξ, toPlane (markedZ D ξ 1) ∂(markedMeasure P μ J O Ms Xb D M)

/-- Statement: `M_var`-almost surely every velocity of the crossing sequence is parallel to the
contact direction `u_ρ`. -/
abbrev Stmt.F811 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D)
    {G : MarkedArrows} (_ : IsMarkedGraph P μ C J O Ms Xb D G)
    {M : Measure (MarkedState D)} (_ : IsMarkedCurrent P μ J O Ms Xb D M),
    ∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), ∀ v : Plane, HasMarkedVelocity D ξ v → ∀ u : Plane, IsSmoothDir μ ξ.ρ u →
      v = inner ℝ v u • u

/-- Statement: the flux identity
`∫ (v · e₂) dM_var = 𝔼[∑_{ρ ∈ 𝒥_int^+(ω)} (B_{ρ+}(0, e₁) - B_{ρ-}(0, e₁))] > 0`, with both sides finite. -/
abbrev Stmt.F812 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    (_ : 0 < Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D)
    {M : Measure (MarkedState D)} (_ : IsMarkedCurrent P μ J O Ms Xb D M)
    (V : MarkedState D → Plane) (_ : AEMeasurable V (markedMeasure P μ J O Ms Xb D M))
    (_ : ∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), HasMarkedVelocity D ξ (V ξ)),
    Integrable (fun ξ : MarkedState D => inner ℝ (V ξ) (toPlane (0, 1))) (markedMeasure P μ J O Ms Xb D M) ∧
      ∫ ξ, inner ℝ (V ξ) (toPlane (0, 1)) ∂(markedMeasure P μ J O Ms Xb D M) =
        ∫ ω, ∑' ρ : ↥(jumpSetIntPlus P μ J O Ms Xb ω),
          (O.Bp (ρ : Slope) ω 0 (1, 0) - O.Bm (ρ : Slope) ω 0 (1, 0)) ∂P ∧
      0 < ∫ ω, ∑' ρ : ↥(jumpSetIntPlus P μ J O Ms Xb ω),
        (O.Bp (ρ : Slope) ω 0 (1, 0) - O.Bm (ρ : Slope) ω 0 (1, 0)) ∂P

/-- Statement: `M_var(Σ_var^+) > 0`, `Σ_var^+` is null-measurable and invariant under `S` and `S⁻¹`,
`P_+` is a probability measure, and its environment marginal is absolutely continuous with respect
to `P`. -/
abbrev Stmt.F813 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    (_ : 0 < Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D)
    {M : Measure (MarkedState D)} (_ : IsMarkedCurrent P μ J O Ms Xb D M),
    0 < markedMeasure P μ J O Ms Xb D M (markedSigmaPlus P μ J O Ms Xb D) ∧ NullMeasurableSet (markedSigmaPlus P μ J O Ms Xb D) M ∧ IsProbabilityMeasure (markedPlusMeasure P μ J O Ms Xb D M) ∧
      (∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), (markedStep D ξ ∈ markedSigmaPlus P μ J O Ms Xb D ↔ ξ ∈ markedSigmaPlus P μ J O Ms Xb D) ∧
        (markedBack D ξ ∈ markedSigmaPlus P μ J O Ms Xb D ↔ ξ ∈ markedSigmaPlus P μ J O Ms Xb D)) ∧
      Measure.map (fun ξ : MarkedState D => ξ.ω) (markedPlusMeasure P μ J O Ms Xb D M) ≪ P

/-- Statement: `S` and `S⁻¹` are `P_+`-almost everywhere measurable and preserve `P_+`. -/
abbrev Stmt.F814 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D)
    {M : Measure (MarkedState D)} (_ : IsMarkedCurrent P μ J O Ms Xb D M),
    AEMeasurable (markedStep D) (markedPlusMeasure P μ J O Ms Xb D M) ∧ AEMeasurable (markedBack D) (markedPlusMeasure P μ J O Ms Xb D M) ∧
      Measure.map (markedStep D) (markedPlusMeasure P μ J O Ms Xb D M) = markedPlusMeasure P μ J O Ms Xb D M ∧ Measure.map (markedBack D) (markedPlusMeasure P μ J O Ms Xb D M) = markedPlusMeasure P μ J O Ms Xb D M

end AhlbergHoffman.A2.PartF
