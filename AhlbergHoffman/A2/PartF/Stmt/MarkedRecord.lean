/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartE.Core.Weight
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/-!
# Statements of `Obligations/MarkedRecord.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/MarkedRecord.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
open scoped Classical

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

/-- Statement: a vertex on `g_{-N}^σ` for infinitely many `N` lies in
`Λ_*^σ(χ) = liminf_N V(g_{-N}^σ(χ))`, and `Λ_*^σ(S^n χ) = Λ_*^σ(χ) - z_n(χ)`. -/
abbrev Stmt.F848 : Prop :=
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
    ∀ᵐ (ξ : MarkedState D) ∂(markedPlusMeasure P μ J O Ms Xb D M), (∀ (σ : Bool) (z : Vertex),
        (∃ᶠ N : ℕ in atTop, ∃ h : markedSideDomain C J O D σ ξ, z ∈ Set.range (markedSideRay C J O D G σ ξ (-(N : ℤ)) h)) →
          z ∈ markedLimInf C J O D G σ ξ) ∧
      ∀ (σ : Bool) (n : ℤ), markedLimInf C J O D G σ (markedIter D n ξ) =
        (fun v => v - markedZ D ξ n) '' markedLimInf C J O D G σ ξ

/-- Statement: for all `ι` and `σ`, `Σ_σ` is null-measurable for `M` and `M_var`-almost surely invariant
under `S` and `S⁻¹`. -/
abbrev Stmt.F849 : Prop :=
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
    ∀ ι σ : Bool, NullMeasurableSet (markedSigmaSide P μ C J O Ms Xb D G ι σ) M ∧
      ∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), (markedStep D ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ ↔ ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ) ∧
        (markedBack D ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ ↔ ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ)

/-- Statement: `P_ι(Σ_- ∪ Σ_+) = 1`: `P_ι`-almost surely `Λ_*^-(χ)` or `Λ_*^+(χ)` is nonempty. -/
abbrev Stmt.F850 : Prop :=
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
    ∀ ι : Bool, ∀ᵐ (ξ : MarkedState D) ∂(markedSplitMeasure P μ C J O Ms Xb D G M ι), ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι false ∨ ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι true

/-- Statement: the trapping property of the rays `g_n^σ`, and `Λ_*^σ(χ)` is closed under the successor
of `𝒢_{ρ,u_σ}` and contains a `𝒢_{ρ,u_σ}`-segment between any two of its vertices. -/
abbrev Stmt.F851 : Prop :=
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
    ∀ᵐ (ξ : MarkedState D) ∂(markedPlusMeasure P μ J O Ms Xb D M), ∀ (σ : Bool) (h : markedSideDomain C J O D σ ξ),
      (∀ (m₁ n m₂ : ℤ) (z : Vertex), m₁ < n → n < m₂ → z ∈ Set.range (markedSideRay C J O D G σ ξ m₁ h) →
        z ∈ Set.range (markedSideRay C J O D G σ ξ m₂ h) → z ∈ Set.range (markedSideRay C J O D G σ ξ n h)) ∧
      (∀ v ∈ markedLimInf C J O D G σ ξ, markedLineSucc C J O D G σ ξ h v ∈ markedLimInf C J O D G σ ξ) ∧
      ∀ v₁ ∈ markedLimInf C J O D G σ ξ, ∀ v₂ ∈ markedLimInf C J O D G σ ξ,
        (∃ k : ℕ, markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v₁ k = v₂ ∧ ∀ i : ℕ, i ≤ k → markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v₁ i ∈ markedLimInf C J O D G σ ξ) ∨
          ∃ k : ℕ, markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v₂ k = v₁ ∧ ∀ i : ℕ, i ≤ k → markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v₂ i ∈ markedLimInf C J O D G σ ξ

/-- Statement: for `v ∈ Λ_*^σ(χ)`, the rays `g_{-N}^σ` with large `N` enter `v` from a neighbour that
changes at most three times, and `v` has exactly one predecessor in `Λ_*^σ(χ)`. -/
abbrev Stmt.F852 : Prop :=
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
    ∀ᵐ (ξ : MarkedState D) ∂(markedPlusMeasure P μ J O Ms Xb D M), ∀ (σ : Bool) (h : markedSideDomain C J O D σ ξ) (v : Vertex), v ∈ markedLimInf C J O D G σ ξ →
      ((∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∃ k : ℕ, markedSideRay C J O D G σ ξ (-(N : ℤ)) h (k + 1) = v) ∧
        ∀ Na Nb Nc : ℕ, Na < Nb → Nb < Nc → ∀ ka kb kc : ℕ,
          markedSideRay C J O D G σ ξ (-(Na : ℤ)) h (ka + 1) = v →
          markedSideRay C J O D G σ ξ (-(Nb : ℤ)) h (kb + 1) = v →
          markedSideRay C J O D G σ ξ (-(Nc : ℤ)) h (kc + 1) = v →
          markedSideRay C J O D G σ ξ (-(Na : ℤ)) h ka = markedSideRay C J O D G σ ξ (-(Nc : ℤ)) h kc →
          markedSideRay C J O D G σ ξ (-(Nb : ℤ)) h kb = markedSideRay C J O D G σ ξ (-(Na : ℤ)) h ka) ∧
      ∃! u' : Vertex, u' ∈ markedLimInf C J O D G σ ξ ∧ markedLineSucc C J O D G σ ξ h u' = v

/-- Statement: `P_+`-almost surely, if `Λ_*^σ(χ)` is nonempty it is the range of an injective bi-infinite
line that follows the successor along `L_*^σ(χ)`, and for `v ∈ Λ_*^σ(χ)` the arrow of `𝒢_{ρ,u_σ}` at
`v - z_n(χ)` in `S^n χ` is the arrow at `v` in `χ`. -/
abbrev Stmt.F853 : Prop :=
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
    ∀ᵐ (ξ : MarkedState D) ∂(markedPlusMeasure P μ J O Ms Xb D M), ∀ (σ : Bool) (h : markedSideDomain C J O D σ ξ),
      ((markedLimInf C J O D G σ ξ).Nonempty → ∃ ℓ : ℤ → Vertex, Function.Injective ℓ ∧
        (∀ k : ℤ, ℓ (k + 1) = markedLineSucc C J O D G σ ξ h (ℓ k)) ∧
          Set.range ℓ = markedLimInf C J O D G σ ξ) ∧
      ∀ (n : ℤ) (h' : markedSideDomain C J O D σ (markedIter D n ξ)) (v : Vertex),
        v ∈ markedLimInf C J O D G σ ξ →
        G (markedIter D n ξ).ω (markedIter D n ξ).ρ (markedSideTime C J O D σ (markedIter D n ξ) h')
            (v - markedZ D ξ n) =
          G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v

/-- Statement: the trajectories of the marked graph are simple and `b_{ρ,u_σ}`-tight, so their finite
subpaths are geodesics. -/
abbrev Stmt.F870 : Prop :=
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
      ∀ (σ : Bool) (h : markedSideDomain C J O D σ ξ) (x : Vertex),
        (∀ k : ℕ, IsTightSuccessor ξ.ω (D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h))
          (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x k) (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x (k + 1))) ∧
        (∀ m : ℕ, (passageTime ξ.ω x (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x m) : ℝ) = D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x m)) ∧
        Function.Injective (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x)

/-- Statement: the trajectories of the marked graph are simple and tight, and for `v ∈ Λ_*^σ(χ)` the
forward ray from `v` is the tail of `g_{-N}^σ` for large `N` and coalesces with every `g_n^σ`. -/
abbrev Stmt.F854 : Prop :=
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
    (∀ᵐ ω ∂P, ∀ ξ : MarkedState D, ξ.ω = ω → ξ ∈ markedSigma P μ J O Ms Xb D →
      ∀ (σ : Bool) (h : markedSideDomain C J O D σ ξ) (x : Vertex),
        (∀ k : ℕ, IsTightSuccessor ξ.ω (D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h))
          (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x k) (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x (k + 1))) ∧
        (∀ m : ℕ, (passageTime ξ.ω x (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x m) : ℝ) = D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x m)) ∧
        Function.Injective (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x)) ∧
      ∀ᵐ (ξ : MarkedState D) ∂(markedPlusMeasure P μ J O Ms Xb D M), ∀ (σ : Bool) (h : markedSideDomain C J O D σ ξ) (v : Vertex), v ∈ markedLimInf C J O D G σ ξ →
        (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ k : ℕ, ∀ j : ℕ,
          markedSideRay C J O D G σ ξ (-(N : ℤ)) h (k + j) = markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v j) ∧
        ∀ n : ℤ, Coalesce (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v) (markedSideRay C J O D G σ ξ n h)

/-- Statement: `y_0` and every `w_n` are `M_var`-almost everywhere measurable, and `M_var`-almost surely
on `Σ_σ` every `w_n(χ)` lies in `Λ_*^σ(χ)` and `w_{n+m}(χ) = z_n(χ) + w_m(S^n χ)`. -/
abbrev Stmt.F855 : Prop :=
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
    ∀ ι σ : Bool, AEMeasurable (markedY0 C J O D G σ) (markedMeasure P μ J O Ms Xb D M) ∧
      (∀ n : ℤ, AEMeasurable (fun ξ : MarkedState D => markedW C J O D G σ ξ n) (markedMeasure P μ J O Ms Xb D M)) ∧
      ∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ → ∀ n m : ℤ,
        markedW C J O D G σ ξ n ∈ markedLimInf C J O D G σ ξ ∧
        markedW C J O D G σ ξ (n + m) = markedZ D ξ n + markedW C J O D G σ (markedIter D n ξ) m

/-- Statement: `P_σ = P_ι(· | Σ_σ)` is a probability measure carried by `Σ_σ`, preserved by `S` and
`S⁻¹`, with `π_Ω # P_σ ≪ P`. -/
abbrev Stmt.F856 : Prop :=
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
    (ι σ : Bool)
    (_ : 0 < markedSplitMeasure P μ C J O Ms Xb D G M ι (markedSigmaSide P μ C J O Ms Xb D G ι σ)),
    IsProbabilityMeasure (markedSideMeasure P μ C J O Ms Xb D G M ι σ) ∧ (∀ᵐ (ξ : MarkedState D) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ), ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ) ∧
      (AEMeasurable (markedStep D) (markedSideMeasure P μ C J O Ms Xb D G M ι σ) ∧ AEMeasurable (markedBack D) (markedSideMeasure P μ C J O Ms Xb D G M ι σ) ∧
        Measure.map (markedStep D) (markedSideMeasure P μ C J O Ms Xb D G M ι σ) = markedSideMeasure P μ C J O Ms Xb D G M ι σ ∧ Measure.map (markedBack D) (markedSideMeasure P μ C J O Ms Xb D G M ι σ) = markedSideMeasure P μ C J O Ms Xb D G M ι σ) ∧
      (∀ᵐ (ξ : MarkedState D) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ), markedBack D (markedStep D ξ) = ξ ∧ markedStep D (markedBack D ξ) = ξ) ∧
      Measure.map (fun ξ : MarkedState D => ξ.ω) (markedSideMeasure P μ C J O Ms Xb D G M ι σ) ≪ P

/-- Statement: if `P_ι(Σ_σ) > 0` there is `R₀` such that the recurrent part `U` of
`{‖y_0(χ)‖₁ ≤ R₀}` has positive `P_σ`-measure and is visited infinitely often under `S` and `S⁻¹`. -/
abbrev Stmt.F857 : Prop :=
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
    (ι σ : Bool)
    (_ : 0 < markedSplitMeasure P μ C J O Ms Xb D G M ι (markedSigmaSide P μ C J O Ms Xb D G ι σ)),
    (∃ R₀ : ℕ, 0 < markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedBase P μ C J O Ms Xb D G ι σ R₀)) ∧
      ∀ R₀ : ℕ, 0 < markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedBase P μ C J O Ms Xb D G ι σ R₀) →
        markedCrossSection P μ C J O Ms Xb D G ι σ R₀ ⊆ markedBase P μ C J O Ms Xb D G ι σ R₀ ∧ markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedBase P μ C J O Ms Xb D G ι σ R₀ \ markedCrossSection P μ C J O Ms Xb D G ι σ R₀) = 0 ∧ 0 < markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ∧
        ∀ᵐ (ξ : MarkedState D) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ), ξ ∈ markedCrossSection P μ C J O Ms Xb D G ι σ R₀ →
          (∃ᶠ n : ℕ in atTop, (markedStep D)^[n] ξ ∈ markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ∧ ∃ᶠ n : ℕ in atTop, (markedBack D)^[n] ξ ∈ markedCrossSection P μ C J O Ms Xb D G ι σ R₀

/-- Statement: when `P_ι(Σ_σ) > 0` and `P_σ(‖y_0‖₁ ≤ R₀) > 0`, the first-return map `S_U` of `S` to the
cross-section `U` and its inverse are almost everywhere measurable and preserve `P_σ(· | U)`;
`P_σ`-almost surely on `U` the return time is the first visit to `U` and the two maps are inverse to each
other; and the two-sided return indices `n_m(χ)` are strictly increasing, with `n_m ≥ m` and
`n_{-m} ≤ -m` for `m ≥ 0`, list exactly the visits of the orbit to `U`, give the iterates of `S_U`, and
satisfy `n_{i+j}(χ) = n_i(χ) + n_j(S^{n_i(χ)} χ)`. -/
abbrev Stmt.F858 : Prop :=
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
    (ι σ : Bool)
    (_ : 0 < markedSplitMeasure P μ C J O Ms Xb D G M ι (markedSigmaSide P μ C J O Ms Xb D G ι σ))
    (R₀ : ℕ)
    (_ : 0 < markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedBase P μ C J O Ms Xb D G ι σ R₀)),
    (AEMeasurable (PartE.inducedMap (markedStep D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀)) ((markedSideMeasure P μ C J O Ms Xb D G M ι σ)[|markedCrossSection P μ C J O Ms Xb D G ι σ R₀]) ∧ AEMeasurable (PartE.inducedBack (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀)) ((markedSideMeasure P μ C J O Ms Xb D G M ι σ)[|markedCrossSection P μ C J O Ms Xb D G ι σ R₀]) ∧
        Measure.map (PartE.inducedMap (markedStep D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀)) ((markedSideMeasure P μ C J O Ms Xb D G M ι σ)[|markedCrossSection P μ C J O Ms Xb D G ι σ R₀]) = (markedSideMeasure P μ C J O Ms Xb D G M ι σ)[|markedCrossSection P μ C J O Ms Xb D G ι σ R₀] ∧
        Measure.map (PartE.inducedBack (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀)) ((markedSideMeasure P μ C J O Ms Xb D G M ι σ)[|markedCrossSection P μ C J O Ms Xb D G ι σ R₀]) = (markedSideMeasure P μ C J O Ms Xb D G M ι σ)[|markedCrossSection P μ C J O Ms Xb D G ι σ R₀]) ∧
      (∀ᵐ (ξ : MarkedState D) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ), ξ ∈ markedCrossSection P μ C J O Ms Xb D G ι σ R₀ →
        (1 ≤ PartE.returnTime (markedStep D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ ∧ PartE.inducedMap (markedStep D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ ∈ markedCrossSection P μ C J O Ms Xb D G ι σ R₀ ∧
          ∀ j : ℕ, 1 ≤ j → j < PartE.returnTime (markedStep D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ → (markedStep D)^[j] ξ ∉ markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ∧
        PartE.inducedBack (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) (PartE.inducedMap (markedStep D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ) = ξ ∧ PartE.inducedMap (markedStep D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) (PartE.inducedBack (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ) = ξ) ∧
      (∀ᵐ (ξ : MarkedState D) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ), ξ ∈ markedCrossSection P μ C J O Ms Xb D G ι σ R₀ →
        (∀ m : ℤ, markedIter D (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ m) ξ ∈ markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ∧ StrictMono (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ) ∧
        (∀ m : ℕ, (m : ℤ) ≤ PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ m ∧ PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ (-(m : ℤ)) ≤ -(m : ℤ)) ∧
        (∀ n : ℤ, markedIter D n ξ ∈ markedCrossSection P μ C J O Ms Xb D G ι σ R₀ ↔ ∃ m : ℤ, PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ m = n) ∧
        (∀ m : ℕ, (PartE.inducedMap (markedStep D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀))^[m] ξ = markedIter D (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ m) ξ) ∧
        ∀ i j : ℤ, PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ (i + j) =
          PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i + PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) (markedIter D (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) ξ) j)

/-- Statement: in the same setting, the step cocycle `K_U^{(m)}` is almost everywhere measurable, `U`
and `Ũ` are null-measurable, the signed step distance from `ℓ(i)` to `ℓ(j)` along an injective line `ℓ`
that follows the successor along `L_*^σ(χ)` is `j - i`, and almost surely on `U`
`K_U^{(i+j)}(χ) = K_U^{(i)}(χ) + K_U^{(j)}(S^{n_i(χ)} χ)`. -/
abbrev Stmt.F859 : Prop :=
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
    (ι σ : Bool)
    (_ : 0 < markedSplitMeasure P μ C J O Ms Xb D G M ι (markedSigmaSide P μ C J O Ms Xb D G ι σ))
    (R₀ : ℕ)
    (_ : 0 < markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedBase P μ C J O Ms Xb D G ι σ R₀)),
    (∀ m : ℤ, AEMeasurable (fun ξ : MarkedState D =>
        if h : markedSideDomain C J O D σ ξ then markedStepCocycle P μ C J O Ms Xb D G ι σ R₀ ξ h m else 0) (markedSideMeasure P μ C J O Ms Xb D G M ι σ)) ∧
      NullMeasurableSet (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) (markedSideMeasure P μ C J O Ms Xb D G M ι σ) ∧ NullMeasurableSet (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) (markedSideMeasure P μ C J O Ms Xb D G M ι σ) ∧
      (∀ᵐ (ξ : MarkedState D) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ), ∀ (h : markedSideDomain C J O D σ ξ) (ℓ : ℤ → Vertex), Function.Injective ℓ →
        (∀ k : ℤ, ℓ (k + 1) = markedLineSucc C J O D G σ ξ h (ℓ k)) → ∀ i j : ℤ,
          PartE.stepDist (fun v => PartE.unitStep (G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v)) (ℓ i) (ℓ j) = j - i) ∧
      ∀ᵐ (ξ : MarkedState D) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ), ξ ∈ markedCrossSection P μ C J O Ms Xb D G ι σ R₀ → ∀ (h : markedSideDomain C J O D σ ξ)
        (i j : ℤ) (h' : markedSideDomain C J O D σ (markedIter D (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) ξ)),
        markedStepCocycle P μ C J O Ms Xb D G ι σ R₀ ξ h (i + j) = markedStepCocycle P μ C J O Ms Xb D G ι σ R₀ ξ h i + markedStepCocycle P μ C J O Ms Xb D G ι σ R₀ (markedIter D (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) ξ) h' j

/-- Statement: in the same setting, `P_σ`-almost surely on `U` there is `c > 0` such that, for every
`u` with `IsSmoothDir μ ρ u`, `w_{n_m}/n_m → c u` and `b_{ρ,u_σ}(w_0, w_{n_m})/n_m → c μ(u)` as
`m → ±∞`; and `K_U^{(m)} → +∞` as `m → +∞`, `K_U^{(m)} → -∞` as `m → -∞`. -/
abbrev Stmt.F860 : Prop :=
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
    (ι σ : Bool)
    (_ : 0 < markedSplitMeasure P μ C J O Ms Xb D G M ι (markedSigmaSide P μ C J O Ms Xb D G ι σ))
    (R₀ : ℕ)
    (_ : 0 < markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedBase P μ C J O Ms Xb D G ι σ R₀)),
    ∀ᵐ (ξ : MarkedState D) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ), ξ ∈ markedCrossSection P μ C J O Ms Xb D G ι σ R₀ → ∀ h : markedSideDomain C J O D σ ξ,
      (∃ c : ℝ, 0 < c ∧ ∀ u : Plane, IsSmoothDir μ ξ.ρ u →
        (Tendsto (fun m : ℕ => (((PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ ((m : ℤ))) : ℝ)⁻¹) • toPlane (markedW C J O D G σ ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ ((m : ℤ))))) atTop (𝓝 (c • u))) ∧ (Tendsto (fun m : ℕ => (((PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ (-(m : ℤ))) : ℝ)⁻¹) • toPlane (markedW C J O D G σ ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ (-(m : ℤ))))) atTop (𝓝 (c • u))) ∧ (Tendsto (fun m : ℕ => (((PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ ((m : ℤ))) : ℝ)⁻¹) * D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ ((m : ℤ))))) atTop (𝓝 (c * μ.1 u))) ∧ (Tendsto (fun m : ℕ => (((PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ (-(m : ℤ))) : ℝ)⁻¹) * D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ (-(m : ℤ))))) atTop (𝓝 (c * μ.1 u)))) ∧
      Tendsto (fun m : ℕ => markedStepCocycle P μ C J O Ms Xb D G ι σ R₀ ξ h (m : ℤ)) atTop atTop ∧
      Tendsto (fun m : ℕ => markedStepCocycle P μ C J O Ms Xb D G ι σ R₀ ξ h (-(m : ℤ))) atTop atBot

/-- Statement: in the same setting, `P_σ`-almost every point of `U` visits the record set `Ũ`
infinitely often under `S_U` and under its inverse, and `P_σ(Ũ) > 0`. -/
abbrev Stmt.F861 : Prop :=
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
    (ι σ : Bool)
    (_ : 0 < markedSplitMeasure P μ C J O Ms Xb D G M ι (markedSigmaSide P μ C J O Ms Xb D G ι σ))
    (R₀ : ℕ)
    (_ : 0 < markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedBase P μ C J O Ms Xb D G ι σ R₀)),
    (∀ᵐ (ξ : MarkedState D) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ), ξ ∈ markedCrossSection P μ C J O Ms Xb D G ι σ R₀ → (∃ᶠ m : ℕ in atTop, (PartE.inducedMap (markedStep D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀))^[m] ξ ∈ markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ∧
        ∃ᶠ m : ℕ in atTop, (PartE.inducedBack (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀))^[m] ξ ∈ markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ∧ 0 < markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedRecordSet P μ C J O Ms Xb D G ι σ R₀)

/-- Statement: the first-return map `S_Ũ` of the record set `Ũ` preserves `P_Ũ`, its return time is
integrable, and each return moves forward along `L_*(χ)`. -/
abbrev Stmt.F862 : Prop :=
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
    (ι σ : Bool)
    (_ : 0 < markedSplitMeasure P μ C J O Ms Xb D G M ι (markedSigmaSide P μ C J O Ms Xb D G ι σ))
    (R₀ : ℕ)
    (_ : 0 < markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedBase P μ C J O Ms Xb D G ι σ R₀)),
    (AEMeasurable (PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀)) (markedRecordMeasure P μ C J O Ms Xb D G M ι σ R₀) ∧ Measure.map (PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀)) (markedRecordMeasure P μ C J O Ms Xb D G M ι σ R₀) = markedRecordMeasure P μ C J O Ms Xb D G M ι σ R₀) ∧
      (∀ᵐ (ξ : MarkedState D) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ), ξ ∈ markedRecordSet P μ C J O Ms Xb D G ι σ R₀ →
        (1 ≤ PartE.returnTime (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ ∧ PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ ∈ markedRecordSet P μ C J O Ms Xb D G ι σ R₀ ∧
          ∀ j : ℕ, 1 ≤ j → j < PartE.returnTime (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ → (markedStep D)^[j] ξ ∉ markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ∧
        PartE.inducedBack (markedBack D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) (PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ) = ξ ∧ PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) (PartE.inducedBack (markedBack D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ) = ξ) ∧
      ∫⁻ ξ in markedRecordSet P μ C J O Ms Xb D G ι σ R₀, (PartE.returnTime (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ : ℝ≥0∞) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ) ≤ 1 ∧
      Integrable (fun ξ : MarkedState D => (PartE.returnTime (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ : ℝ)) (markedRecordMeasure P μ C J O Ms Xb D G M ι σ R₀) ∧
      ∀ᵐ (ξ : MarkedState D) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ), ξ ∈ markedRecordSet P μ C J O Ms Xb D G ι σ R₀ →
        1 ≤ markedRecordIndex P μ C J O Ms Xb D G ι σ R₀ ξ ∧
        PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ = (PartE.inducedMap (markedStep D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀))^[markedRecordIndex P μ C J O Ms Xb D G ι σ R₀ ξ] ξ ∧
        ((PartE.returnTime (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ : ℕ) : ℤ) = PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ (markedRecordIndex P μ C J O Ms Xb D G ι σ R₀ ξ : ℕ) ∧
        ∀ h : markedSideDomain C J O D σ ξ,
          1 ≤ markedRecordStep P μ C J O Ms Xb D G ι σ R₀ ξ h ∧
          markedW C J O D G σ ξ (PartE.returnTime (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ : ℕ) =
            markedLineVertex C J O D G σ ξ h (markedRecordStep P μ C J O Ms Xb D G ι σ R₀ ξ h).toNat

/-- Statement: in the same setting, `P_σ`-almost surely on `Ũ`, with `τ` the first return time of `S`
to `Ũ`: `0 ≤ D_Ũ = T(w_0, w_τ) - B_ref(w_0, w_τ) ≤ 2 T(w_0, w_τ)`, and `T(w_0, w_τ)` is at most
`T(0, y_0(χ)) + ∑_{j<τ} T(0, z_1(S^j χ)) + T(0, y_0(S^τ χ))`, each passage time in the environment of
its state. -/
abbrev Stmt.F863 : Prop :=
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
    (ι σ : Bool)
    (_ : 0 < markedSplitMeasure P μ C J O Ms Xb D G M ι (markedSigmaSide P μ C J O Ms Xb D G ι σ))
    (R₀ : ℕ)
    (_ : 0 < markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedBase P μ C J O Ms Xb D G ι σ R₀)),
    ∀ᵐ (ξ : MarkedState D) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ), ξ ∈ markedRecordSet P μ C J O Ms Xb D G ι σ R₀ → ∀ h : markedSideDomain C J O D σ ξ,
      0 ≤ markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h ∧
      markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h = (passageTime ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (PartE.returnTime (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ : ℕ)) : ℝ) - refCocycle O ι ξ.ρ ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (PartE.returnTime (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ : ℕ)) ∧
      markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h ≤ 2 * (passageTime ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (PartE.returnTime (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ : ℕ)) : ℝ) ∧
      (passageTime ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (PartE.returnTime (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ : ℕ)) : ℝ) ≤ (passageTime ξ.ω 0 (markedY0 C J O D G σ ξ) : ℝ) +
        (∑ j ∈ Finset.range (PartE.returnTime (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ),
          (passageTime (((markedStep D))^[j] ξ).ω 0 (markedZ D (((markedStep D))^[j] ξ) 1) : ℝ)) +
        (passageTime (((markedStep D))^[PartE.returnTime (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ] ξ).ω 0 (markedY0 C J O D G σ (((markedStep D))^[PartE.returnTime (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ] ξ)) : ℝ)

/-- Statement: in the same setting, `D_Ũ` is `P_Ũ`-integrable and
`∫_Ũ D_Ũ dP_σ ≤ (96 𝔼[W_{K_{R₀}} W_{K₂}] + 48 𝔼[W_{K₂}²]) / M_var(Σ_σ)`. -/
abbrev Stmt.F864 : Prop :=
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
    (ι σ : Bool)
    (_ : 0 < markedSplitMeasure P μ C J O Ms Xb D G M ι (markedSigmaSide P μ C J O Ms Xb D G ι σ))
    (R₀ : ℕ)
    (_ : 0 < markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedBase P μ C J O Ms Xb D G ι σ R₀)),
    Integrable (fun ξ : MarkedState D => if h : markedSideDomain C J O D σ ξ then markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h else 0) (markedRecordMeasure P μ C J O Ms Xb D G M ι σ R₀) ∧
      ∫⁻ ξ in markedRecordSet P μ C J O Ms Xb D G ι σ R₀, ENNReal.ofReal ((if h : markedSideDomain C J O D σ (ξ) then markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ (ξ) h else 0)) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ) ≤
        (96 * ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω R₀ * PartE.boxWeight ω 2) ∂P + 48 * ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω 2) ^ 2 ∂P) / markedMeasure P μ J O Ms Xb D M (markedSigmaSide P μ C J O Ms Xb D G ι σ)

/-- Statement: in the same setting, `P_σ`-almost surely on `Ũ`, with `n_q` the `q`-th return index to
`Ũ`: the first `q` record steps `K_Ũ` along `S_Ũ` sum to at least `q`, and the line `L_*` of `S_Ũ^q χ`
is that of `χ` shifted by `z_{n_q}` and advanced by this sum; the defects `D_Ũ` of the first `q`
returns sum to `T(w_0, w_{n_q}) - B_ref(w_0, w_{n_q})`; and this difference divided by `n_q` tends
to `0`. -/
abbrev Stmt.F865 : Prop :=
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
    (ι σ : Bool)
    (_ : 0 < markedSplitMeasure P μ C J O Ms Xb D G M ι (markedSigmaSide P μ C J O Ms Xb D G ι σ))
    (R₀ : ℕ)
    (_ : 0 < markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedBase P μ C J O Ms Xb D G ι σ R₀)),
    ∀ᵐ (ξ : MarkedState D) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ), ξ ∈ markedRecordSet P μ C J O Ms Xb D G ι σ R₀ →
      (∀ q : ℕ, (q : ℤ) ≤ (∑ i ∈ Finset.range q, (if h' : markedSideDomain C J O D σ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[i] ξ) then markedRecordStep P μ C J O Ms Xb D G ι σ R₀ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[i] ξ) h' else 0)) ∧
        ∀ (h : markedSideDomain C J O D σ ξ) (hq : markedSideDomain C J O D σ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[q] ξ)) (k : ℕ),
          markedLineVertex C J O D G σ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[q] ξ) hq k + markedZ D ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ (q : ℤ)) = markedLineVertex C J O D G σ ξ h ((∑ i ∈ Finset.range q, (if h' : markedSideDomain C J O D σ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[i] ξ) then markedRecordStep P μ C J O Ms Xb D G ι σ R₀ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[i] ξ) h' else 0)).toNat + k)) ∧
      (∀ q : ℕ, ∑ i ∈ Finset.range q, (if h : markedSideDomain C J O D σ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[i] ξ) then markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[i] ξ) h else 0) = (passageTime ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ (q : ℤ))) : ℝ) - refCocycle O ι ξ.ρ ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ (q : ℤ)))) ∧
      Tendsto (fun q : ℕ => ((PartE.returnIndex (markedStep D) (markedBack D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ (q : ℤ) : ℤ) : ℝ)⁻¹ * ((passageTime ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ (q : ℤ))) : ℝ) - refCocycle O ι ξ.ρ ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ (q : ℤ))))) atTop (𝓝 0)

/-- Statement: the record defect `D_Ũ` has zero conditional mean, hence vanishes, so every forward
edge of `L_*(χ)` has zero defect and `L_*(χ)` follows `G_ref`. -/
abbrev Stmt.F866 : Prop :=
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
    (ι σ : Bool)
    (_ : 0 < markedSplitMeasure P μ C J O Ms Xb D G M ι (markedSigmaSide P μ C J O Ms Xb D G ι σ))
    (R₀ : ℕ)
    (_ : 0 < markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedBase P μ C J O Ms Xb D G ι σ R₀))
    (T : MarkedState D → MarkedState D) (_ : Measurable T)
    (_ : T =ᵐ[markedRecordMeasure P μ C J O Ms Xb D G M ι σ R₀] PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀)),
    (markedRecordMeasure P μ C J O Ms Xb D G M ι σ R₀)[(fun ξ : MarkedState D => if h : markedSideDomain C J O D σ ξ then markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h else 0) | MeasurableSpace.invariants T] =ᵐ[markedRecordMeasure P μ C J O Ms Xb D G M ι σ R₀] 0 ∧
      (∀ᵐ (ξ : MarkedState D) ∂(markedRecordMeasure P μ C J O Ms Xb D G M ι σ R₀), ∀ h : markedSideDomain C J O D σ ξ, markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h = 0) ∧
      (∀ᵐ (ξ : MarkedState D) ∂(markedRecordMeasure P μ C J O Ms Xb D G M ι σ R₀), ∀ (h : markedSideDomain C J O D σ ξ) (k : ℕ),
        refDefect O ι ξ.ρ ξ.ω (markedLineVertex C J O D G σ ξ h k) (markedLineVertex C J O D G σ ξ h (k + 1))
          (markedRay_adj G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0) k) = 0) ∧
      ∀ᵐ (ξ : MarkedState D) ∂(markedRecordMeasure P μ C J O Ms Xb D G M ι σ R₀), ∀ (h : markedSideDomain C J O D σ ξ) (k : ℕ),
        markedLineVertex C J O D G σ ξ h k = refRay O ι ξ.ρ ξ.ω ((markedW C J O D G σ ξ 0)) k

/-- Statement: `P_ι(Σ_σ) = 0` for both signs `σ` and both `ι`. -/
abbrev Stmt.F867 : Prop :=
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
    ∀ ι σ : Bool, markedSplitMeasure P μ C J O Ms Xb D G M ι (markedSigmaSide P μ C J O Ms Xb D G ι σ) = 0

end AhlbergHoffman.A2.PartF
