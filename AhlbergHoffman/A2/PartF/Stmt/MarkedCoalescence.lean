/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartC.Defs
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.LineWinding
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.Infra.Planar.Winding
public import AhlbergHoffman.Infra.Planar.Cocycle

/-!
# Statements of `Obligations/MarkedCoalescence.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/MarkedCoalescence.lean`,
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

/-- Statement: for both signs `σ`, the event that a vertex `v` lies on the ray `g_n^σ` and the event that
`g_m^σ` and `g_n^σ` coalesce are null-measurable for `M_var`. -/
abbrev Stmt.F815 : Prop :=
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
    (∀ (σ : Bool) (n : ℤ) (v : Vertex), NullMeasurableSet
        {ξ : MarkedState D | ∃ h : markedSideDomain C J O D σ ξ, v ∈ Set.range (markedSideRay C J O D G σ ξ n h)}
        (markedMeasure P μ J O Ms Xb D M)) ∧
      ∀ (σ : Bool) (m n : ℤ), NullMeasurableSet
        {ξ : MarkedState D | ∃ h : markedSideDomain C J O D σ ξ,
          Coalesce (markedSideRay C J O D G σ ξ m h) (markedSideRay C J O D G σ ξ n h)} (markedMeasure P μ J O Ms Xb D M)

/-- Statement: the mass-transport bound `E_{P_+}[|C(0; χ)| 1{min C(0; χ) = 0}] ≤ 1` for the classes
`C(m; χ)` of `∼_σ`, for both signs. -/
abbrev Stmt.F816 : Prop :=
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
    ∀ σ : Bool, ∫⁻ ξ in {ξ : MarkedState D | IsLeast {n : ℤ | ∃ h : markedSideDomain C J O D σ ξ, Coalesce (markedSideRay C J O D G σ ξ 0 h) (markedSideRay C J O D G σ ξ n h)} 0},
      (({n : ℤ | ∃ h : markedSideDomain C J O D σ ξ, Coalesce (markedSideRay C J O D G σ ξ 0 h) (markedSideRay C J O D G σ ξ n h)}.encard : ℕ∞) : ℝ≥0∞) ∂(markedPlusMeasure P μ J O Ms Xb D M) ≤ 1

/-- Statement: `P_+`-almost surely no `∼_σ`-class is infinite and bounded on one side, for both
signs. -/
abbrev Stmt.F817 : Prop :=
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
    ∀ᵐ (ξ : MarkedState D) ∂(markedPlusMeasure P μ J O Ms Xb D M), ∀ (σ : Bool) (m : ℤ), ({n : ℤ | ∃ h : markedSideDomain C J O D σ ξ, Coalesce (markedSideRay C J O D G σ ξ m h) (markedSideRay C J O D G σ ξ n h)}).Infinite →
      ¬ BddBelow {n : ℤ | ∃ h : markedSideDomain C J O D σ ξ, Coalesce (markedSideRay C J O D G σ ξ m h) (markedSideRay C J O D G σ ξ n h)} ∧ ¬ BddAbove {n : ℤ | ∃ h : markedSideDomain C J O D σ ξ, Coalesce (markedSideRay C J O D G σ ξ m h) (markedSideRay C J O D G σ ξ n h)}

/-- Statement: if the class of `0` is finite with least element `0` with positive `P_+`-probability,
then with positive probability, for all large `N`, at least `δ N` indices `j < N` have roots in
`[-C₁ N, C₁ N]²` and pairwise non-coalescing rays `g_j^σ`. -/
abbrev Stmt.F818 : Prop :=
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
    {M : Measure (MarkedState D)} (_ : IsMarkedCurrent P μ J O Ms Xb D M)
    (σ : Bool)
    (_ : 0 < markedPlusMeasure P μ J O Ms Xb D M {ξ : MarkedState D | ({n : ℤ | ∃ h : markedSideDomain C J O D σ ξ, Coalesce (markedSideRay C J O D G σ ξ 0 h) (markedSideRay C J O D G σ ξ n h)}).Finite ∧ IsLeast {n : ℤ | ∃ h : markedSideDomain C J O D σ ξ, Coalesce (markedSideRay C J O D G σ ξ 0 h) (markedSideRay C J O D G σ ξ n h)} 0}),
    ∃ δ : ℝ, 0 < δ ∧ ∃ C₁ : ℕ, ∃ E : Set (MarkedState D), MeasurableSet E ∧ 0 < markedPlusMeasure P μ J O Ms Xb D M E ∧
      ∀ ξ ∈ E, ∀ᶠ N : ℕ in atTop, ∃ Js : Finset ℤ, δ * (N : ℝ) ≤ (Js.card : ℝ) ∧
        (∀ j ∈ Js, 0 ≤ j ∧ j < (N : ℤ) ∧ ∃ h : markedSideDomain C J O D σ ξ,
          max |(markedSideRay C J O D G σ ξ j h 0).1| |(markedSideRay C J O D G σ ξ j h 0).2| ≤ ((C₁ * N : ℕ) : ℤ)) ∧
        ∀ j ∈ Js, ∀ j' ∈ Js, j ≠ j' → ∀ h : markedSideDomain C J O D σ ξ,
          ¬ Coalesce (markedSideRay C J O D G σ ξ j h) (markedSideRay C J O D G σ ξ j' h)

/-- Statement: the number of pairwise non-coalescing rays `g_j^σ` with roots in the box `K_N` is at
most the maximal number of disjoint geodesic rays with roots in `K_N`. -/
abbrev Stmt.F819 : Prop :=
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
      ∀ (σ : Bool) (h : markedSideDomain C J O D σ ξ) (N : ℕ) (Js : Finset ℤ),
        (∀ j ∈ Js, max |(markedSideRay C J O D G σ ξ j h 0).1| |(markedSideRay C J O D G σ ξ j h 0).2| ≤ (N : ℤ)) →
        (∀ j ∈ Js, ∀ j' ∈ Js, j ≠ j' → ¬ Coalesce (markedSideRay C J O D G σ ξ j h) (markedSideRay C J O D G σ ξ j' h)) →
        Js.card ≤ PartC.rayPacking ω N

/-- Statement: for both signs, the event that the class of `0` for `∼_σ` is finite with least
element `0` is `P_+`-null. -/
abbrev Stmt.F820 : Prop :=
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
    ∀ σ : Bool, markedPlusMeasure P μ J O Ms Xb D M {ξ : MarkedState D | ({n : ℤ | ∃ h : markedSideDomain C J O D σ ξ, Coalesce (markedSideRay C J O D G σ ξ 0 h) (markedSideRay C J O D G σ ξ n h)}).Finite ∧ IsLeast {n : ℤ | ∃ h : markedSideDomain C J O D σ ξ, Coalesce (markedSideRay C J O D G σ ξ 0 h) (markedSideRay C J O D G σ ξ n h)} 0} = 0

/-- Statement: `P_+`-almost surely every `∼_σ`-class is unbounded above and below, for both signs. -/
abbrev Stmt.F821 : Prop :=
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
    ∀ᵐ (ξ : MarkedState D) ∂(markedPlusMeasure P μ J O Ms Xb D M), ∀ (σ : Bool) (m N : ℤ), (∃ n : ℤ, N < n ∧ n ∈ {n : ℤ | ∃ h : markedSideDomain C J O D σ ξ, Coalesce (markedSideRay C J O D G σ ξ m h) (markedSideRay C J O D G σ ξ n h)}) ∧
      ∃ n : ℤ, n < N ∧ n ∈ {n : ℤ | ∃ h : markedSideDomain C J O D σ ξ, Coalesce (markedSideRay C J O D G σ ξ m h) (markedSideRay C J O D G σ ξ n h)}

/-- Statement: the walk along the orbit: almost surely, for every state of `Σ_var` and `m₁ < m₂`, there is
a trail of the square lattice, in doubled coordinates, from the midpoint of `ẽ_{m₁}` to the midpoint of
`ẽ_{m₂}` that passes alternately through the midpoints of the crossed edges `ẽ_k` and the centers of the
cells `q_k`. -/
abbrev Stmt.F822 : Prop :=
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
      ∀ (m₁ m₂ : ℤ), m₁ < m₂ → ∀ (pt cen : ℤ → ℤ × ℤ),
        (∀ k, pt k = markedXMinus D ξ k + markedXPlus D ξ k) →
        (∀ k, cen k = (2 : ℤ) • (markedAt D ξ k).q + (1, 1)) →
        ∃ γ : Planar.squareLattice.Walk (pt m₁) (pt m₂), γ.IsTrail ∧
          (∀ z ∈ γ.support,
            (∃ k, m₁ ≤ k ∧ k ≤ m₂ ∧ z = pt k) ∨ ∃ k, m₁ ≤ k ∧ k < m₂ ∧ z = cen k) ∧
          ∀ k, m₁ ≤ k → k ≤ m₂ →
            (γ.darts.map (·.toProd)).filter (fun e => e.1 = pt k ∨ e.2 = pt k) =
              (if k = m₁ then [] else [(cen (k - 1), pt k)]) ++
                (if k = m₂ then [] else [(pt k, cen k)])

/-- Statement: the closing walk: almost surely, for every state of `Σ_var`, sign `σ` and `m₁ < m₂` such
that `g_{m₁}^σ` and `g_{m₂}^σ` meet, there is a trail, in doubled coordinates, from the midpoint of
`ẽ_{m₂}` to the midpoint of `ẽ_{m₁}` along the two rays up to their first common vertex. -/
abbrev Stmt.F823 : Prop :=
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
      ∀ (σ : Bool) (h : markedSideDomain C J O D σ ξ) (m₁ m₂ : ℤ), m₁ < m₂ → ∀ (i j : ℕ), markedSideRay C J O D G σ ξ m₁ h i = markedSideRay C J O D G σ ξ m₂ h j →
        (∀ i' < i, ∀ j' : ℕ, markedSideRay C J O D G σ ξ m₁ h i' ≠ markedSideRay C J O D G σ ξ m₂ h j') →
        ∀ pt : ℤ → ℤ × ℤ, (∀ k, pt k = markedXMinus D ξ k + markedXPlus D ξ k) →
        ∃ β : Planar.squareLattice.Walk (pt m₂) (pt m₁), β.IsTrail ∧
          (∀ z ∈ β.support, z = pt m₁ ∨ z = pt m₂ ∨
            (∃ l ≤ i, z = (2 : ℤ) • markedSideRay C J O D G σ ξ m₁ h l) ∨
            (∃ l ≤ j, z = (2 : ℤ) • markedSideRay C J O D G σ ξ m₂ h l) ∨
            (∃ l < i, z = markedSideRay C J O D G σ ξ m₁ h l + markedSideRay C J O D G σ ξ m₁ h (l + 1)) ∨
            ∃ l < j, z = markedSideRay C J O D G σ ξ m₂ h l + markedSideRay C J O D G σ ξ m₂ h (l + 1)) ∧
          (β.darts.map (·.toProd)).filter (fun e => e.1 = pt m₂ ∨ e.2 = pt m₂) =
            [(pt m₂, (2 : ℤ) • markedSideRay C J O D G σ ξ m₂ h 0)] ∧
          (β.darts.map (·.toProd)).filter (fun e => e.1 = pt m₁ ∨ e.2 = pt m₁) =
            [((2 : ℤ) • markedSideRay C J O D G σ ξ m₁ h 0, pt m₁)]

/-- Statement: the winding number of the closed curve: in the same situation, there is an integer
function `W` on the vertices, zero far from the origin, that takes the same value at adjacent vertices
off the two ray segments (up to the first common vertex) lying on the same side of the level `s`, and
with `W(g_k^σ(0)) ≠ W(g_k^{-σ}(0))` for `m₁ < k < m₂` when `g_k^σ(0)` is not on the segments. -/
abbrev Stmt.F824 : Prop :=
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
      ∀ (σ : Bool) (h : markedSideDomain C J O D σ ξ) (h' : markedSideDomain C J O D (!σ) ξ)
        (m₁ m₂ : ℤ), m₁ < m₂ → ∀ (i j : ℕ), markedSideRay C J O D G σ ξ m₁ h i = markedSideRay C J O D G σ ξ m₂ h j →
        (∀ i' < i, ∀ j' : ℕ, markedSideRay C J O D G σ ξ m₁ h i' ≠ markedSideRay C J O D G σ ξ m₂ h j') →
        ∀ S : Set Vertex, S = markedSideRay C J O D G σ ξ m₁ h '' Iic i ∪ markedSideRay C J O D G σ ξ m₂ h '' Iic j →
        ∃ W : Vertex → ℤ, (∃ R : ℤ, ∀ y : Vertex, R ≤ max |y.1| |y.2| → W y = 0) ∧
          (∀ y y' : Vertex, Planar.squareLattice.Adj y y' → y ∉ S → y' ∉ S →
            ((ξ.s < Profile (D.bAt ξ.ρ) ξ.ω ξ.t y ∧ ξ.s < Profile (D.bAt ξ.ρ) ξ.ω ξ.t y') ∨
              (Profile (D.bAt ξ.ρ) ξ.ω ξ.t y < ξ.s ∧ Profile (D.bAt ξ.ρ) ξ.ω ξ.t y' < ξ.s)) → W y = W y') ∧
          ∀ k : ℤ, m₁ < k → k < m₂ → markedSideRay C J O D G σ ξ k h 0 ∉ S →
            W (markedSideRay C J O D G σ ξ k h 0) ≠ W (markedSideRay C J O D G (!σ) ξ k h' 0)

/-- Statement: the Jordan trap: in the same situation, there is a finite set that contains the first
common vertex and the roots `g_n^σ(0)`, `m₁ < n < m₂`, and is closed under the successor of the marked
graph at its other vertices in the phase of `σ`. -/
abbrev Stmt.F825 : Prop :=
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
      ∀ (σ : Bool) (h : markedSideDomain C J O D σ ξ) (m₁ m₂ : ℤ), m₁ < m₂ → ∀ (i j : ℕ), markedSideRay C J O D G σ ξ m₁ h i = markedSideRay C J O D G σ ξ m₂ h j →
        (∀ i' < i, ∀ j' : ℕ, markedSideRay C J O D G σ ξ m₁ h i' ≠ markedSideRay C J O D G σ ξ m₂ h j') →
        ∃ B : Finset Vertex, markedSideRay C J O D G σ ξ m₁ h i ∈ B ∧
          (∀ n : ℤ, m₁ < n → n < m₂ → markedSideRay C J O D G σ ξ n h 0 ∈ B) ∧
          ∀ y ∈ B, y ≠ markedSideRay C J O D G σ ξ m₁ h i →
            (if σ then Profile (D.bAt ξ.ρ) ξ.ω ξ.t y < ξ.s else ξ.s < Profile (D.bAt ξ.ρ) ξ.ω ξ.t y) →
              markedLineSucc C J O D G σ ξ h y ∈ B

/-- Statement: the trapping property: for `m₁ < n < m₂`, the first common vertex of `g_{m₁}^σ` and
`g_{m₂}^σ` lies on `g_n^σ`. -/
abbrev Stmt.F826 : Prop :=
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
      ∀ (σ : Bool) (h : markedSideDomain C J O D σ ξ) (m₁ n m₂ : ℤ), m₁ < n → n < m₂ → ∀ (i j : ℕ), markedSideRay C J O D G σ ξ m₁ h i = markedSideRay C J O D G σ ξ m₂ h j →
        (∀ i' < i, ∀ j' : ℕ, markedSideRay C J O D G σ ξ m₁ h i' ≠ markedSideRay C J O D G σ ξ m₂ h j') →
        markedSideRay C J O D G σ ξ m₁ h i ∈ Set.range (markedSideRay C J O D G σ ξ n h)

/-- Statement: `P_+`-almost surely all left rays `g_n^-` coalesce into one end and all right rays
`g_n^+` coalesce into one end. -/
abbrev Stmt.F827 : Prop :=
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
    ∀ᵐ (ξ : MarkedState D) ∂(markedPlusMeasure P μ J O Ms Xb D M), ∀ (σ : Bool) (h : markedSideDomain C J O D σ ξ) (m n : ℤ),
      Coalesce (markedSideRay C J O D G σ ξ m h) (markedSideRay C J O D G σ ξ n h)

/-- Statement: every left ray `g_m^-` is vertex-disjoint from every right ray `g_n^+`, and each
`Λ_m = (g_m^+)⁻¹ ∪ ẽ_m ∪ g_m^-` is a proper simple bi-infinite lattice path. -/
abbrev Stmt.F828 : Prop :=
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
      ∀ (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
        (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty),
        (∀ m n : ℤ, Disjoint (Set.range (markedLeftRay C J O D G ξ m hu))
          (Set.range (markedRightRay C J O D G ξ n hl))) ∧
        (∀ m n : ℤ, ¬ Coalesce (markedLeftRay C J O D G ξ m hu) (markedRightRay C J O D G ξ n hl)) ∧
        ∀ (m : ℤ) (Λ : ℤ → Vertex), (∀ k : ℤ, Λ k = if 0 ≤ k then markedLeftRay C J O D G ξ m hu k.toNat else markedRightRay C J O D G ξ m hl (-k - 1).toNat) →
          Planar.IsLine Planar.squareLattice Λ ∧
            Tendsto (fun k : ℤ => ‖toPlane (Λ k)‖) (cocompact ℤ) atTop

/-- Statement: the level curve crosses `Λ_m` once, from its left to its right: for `n ≥ m` no corner
of the cell `q_n` is on the left of `Λ_m`, and for `n < m` none is on its right. -/
abbrev Stmt.F829 : Prop :=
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
      ∀ (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
        (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) (m n : ℤ) (Λ : ℤ → Vertex), (∀ k : ℤ, Λ k = if 0 ≤ k then markedLeftRay C J O D G ξ m hu k.toNat else markedRightRay C J O D G ξ m hl (-k - 1).toNat) →
        (∀ k : Fin 4, (m ≤ n → ¬ Planar.IsLeftOf Λ (corner (markedAt D ξ n).q k)) ∧
          (n < m → ¬ Planar.IsRightOf Λ (corner (markedAt D ξ n).q k))) ∧
        (m < n → ¬ Planar.IsLeftOf Λ (markedXMinus D ξ n) ∧ ¬ Planar.IsLeftOf Λ (markedXPlus D ξ n)) ∧
        (n < m → ¬ Planar.IsRightOf Λ (markedXMinus D ξ n) ∧ ¬ Planar.IsRightOf Λ (markedXPlus D ξ n))

/-- Statement: a geodesic ray `c` that coalesces with neither `g_m^+` nor `g_m^-` eventually leaves
`Λ_m`, and it is eventually on the left of `Λ_m` iff the ends of `g_m^+`, `g_m^-`, `c` are in counterclockwise
order. -/
abbrev Stmt.F830 : Prop :=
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
      ∀ (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
        (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) (m : ℤ) (Λ : ℤ → Vertex), (∀ k : ℤ, Λ k = if 0 ≤ k then markedLeftRay C J O D G ξ m hu k.toNat else markedRightRay C J O D G ξ m hl (-k - 1).toNat) →
        ∀ c : Ray, c ∈ rays ξ.ω (c 0) → ¬ Coalesce c (markedRightRay C J O D G ξ m hl) →
          ¬ Coalesce c (markedLeftRay C J O D G ξ m hu) →
          (∀ᶠ k : ℕ in atTop, c k ∉ Set.range Λ) ∧
          ((∀ᶠ k : ℕ in atTop, Planar.IsLeftOf Λ (c k)) ↔
            EndsCCW (markedRightRay C J O D G ξ m hl) (markedLeftRay C J O D G ξ m hu) c)

/-- Statement: the pocket is thin at infinity: `P_+`-almost surely the vertices on the right of `Λ_m`
far from the origin lie in every cone around `u_ρ`. -/
abbrev Stmt.F831 : Prop :=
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
    ∀ᵐ (ξ : MarkedState D) ∂(markedPlusMeasure P μ J O Ms Xb D M), ∀ (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
      (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) (u : Plane), IsSmoothDir μ ξ.ρ u →
      ∀ (m : ℤ) (Λ : ℤ → Vertex), (∀ k : ℤ, Λ k = if 0 ≤ k then markedLeftRay C J O D G ξ m hu k.toNat else markedRightRay C J O D G ξ m hl (-k - 1).toNat) →
        ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : Vertex, Planar.IsRightOf Λ z → R ≤ ‖toPlane z‖ →
          ‖(‖toPlane z‖)⁻¹ • toPlane z - u‖ < ε

/-- Statement: `P_+`-almost surely the tail of the cut ray `G_{r⋆}(x̃_0^-)` lies on the left of
`Λ_0`. -/
abbrev Stmt.F832 : Prop :=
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
    ∀ᵐ (ξ : MarkedState D) ∂(markedPlusMeasure P μ J O Ms Xb D M), ∀ (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
      (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) (Λ : ℤ → Vertex),
      (∀ k : ℤ, Λ k = if 0 ≤ k then markedLeftRay C J O D G ξ 0 hu k.toNat else markedRightRay C J O D G ξ 0 hl (-k - 1).toNat) →
      ∀ᶠ k : ℕ in atTop, Planar.IsLeftOf Λ (C.G J.rStar ξ.ω (markedXMinus D ξ 0) k)

/-- Statement of `ae_markedEndsOrder` (`Obligations/MarkedCoalescence.lean`). -/
abbrev Stmt.F833 : Prop :=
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
    ∀ᵐ (ξ : MarkedState D) ∂(markedPlusMeasure P μ J O Ms Xb D M), ∀ (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
      (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty),
      cutLE C J ξ.ω 0 (O.Gp ξ.ρ ξ.ω 0) (markedRightRay C J O D G ξ 0 hl) ∧
      cutLT C J ξ.ω 0 (markedRightRay C J O D G ξ 0 hl) (markedLeftRay C J O D G ξ 0 hu) ∧
      cutLE C J ξ.ω 0 (markedLeftRay C J O D G ξ 0 hu) (O.Gm ξ.ρ ξ.ω 0)

/-- Statement: `Σ_good^+` (`markedGood`) is `P_+`-full, null-measurable for `M` and invariant under
`S` and `S⁻¹`. -/
abbrev Stmt.F834 : Prop :=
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
    (∀ᵐ (ξ : MarkedState D) ∂(markedPlusMeasure P μ J O Ms Xb D M), ξ ∈ markedGood P μ C J O Ms Xb D G) ∧
      NullMeasurableSet (markedGood P μ C J O Ms Xb D G) M ∧
      ∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), (markedStep D ξ ∈ markedGood P μ C J O Ms Xb D G ↔ ξ ∈ markedGood P μ C J O Ms Xb D G) ∧
        (markedBack D ξ ∈ markedGood P μ C J O Ms Xb D G ↔ ξ ∈ markedGood P μ C J O Ms Xb D G)

end AhlbergHoffman.A2.PartF
