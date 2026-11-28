/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartF.Core.Constants

/-!
# Statements of `Obligations/JumpDiverge.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/JumpDiverge.lean`,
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

/-- Statement of `exists_data_palmIntPlus_pos_of_palmIntMinus_pos` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F543 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (_ : 0 < Q₀ (palmIntMinus μ C J t₀ (H₀ : ℝ) O)),
    ∃ (C' : Canon) (O' : OneSided) (X' : Config → Slope → ℤ → Vertex)
      (R' : Config × Slope → Config × Slope) (Q₀' : Measure (Config × Slope)),
      IsCanon P C' ∧ IsOneSided P μ Q J C' O' ∧ 0 < P (heavyEventA μ C' J t₀ (H₀ : ℝ) 0) ∧
      IsSiteData μ C' J t₀ (H₀ : ℝ) X' ∧ IsPalmInverse P μ C' J t₀ (H₀ : ℝ) X' R' ∧
      IsPalmMeasure P μ C' J t₀ (H₀ : ℝ) Q₀' ∧ 0 < Q₀' (palmIntPlus μ C' J t₀ (H₀ : ℝ) O')

/-- Statement of `measure_palmIntPlus_diff_palmIntPlusRec` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F544 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀),
    NullMeasurableSet (palmIntPlus μ C J t₀ (H₀ : ℝ) O) Q₀ ∧
      NullMeasurableSet (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Q₀ ∧
      Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O \ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) = 0

/-- Statement of `exists_isIntSiteData` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F545 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ}
    (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀) (Xint : Set (Config × Slope)),
    ∃ Y : Config → Slope → ℤ → Vertex, IsIntSiteData μ C J t₀ (H₀ : ℝ) Xint Y

/-- Statement of `ae_isIntSiteEnumeration_of_mem_palmIntPlusRec` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F546 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex}
    (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X) {R : Config × Slope → Config × Slope}
    (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R) {Y : Config → Slope → ℤ → Vertex}
    (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      IsIntSiteEnumeration μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω ρ (Y ω ρ) ∧
      ∀ m : ℤ, (latticeShift (Y ω ρ m) ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
        ∀ k : ℤ, Y (latticeShift (Y ω ρ m) ω) ρ k = Y ω ρ (m + k) - Y ω ρ m

/-- Statement of `ae_siteShift_int_eq_inducedMap` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F871 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Y : Config → Slope → ℤ → Vertex}
    (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      siteShift Y (ω, ρ) =
        PartE.inducedMap (siteShift X) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) (ω, ρ) ∧
      (latticeShift (Y ω ρ (-1)) ω, ρ) =
        PartE.inducedBack R (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) (ω, ρ)

/-- Statement of `siteShift_int_eq_inducedMap_measurePreserving` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F547 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y),
    (∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      siteShift Y (ω, ρ) =
        PartE.inducedMap (siteShift X) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) (ω, ρ) ∧
      (latticeShift (Y ω ρ (-1)) ω, ρ) =
        PartE.inducedBack R (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) (ω, ρ)) ∧
    AEMeasurable (siteShift Y) (Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)) ∧
    Measure.map (siteShift Y) (Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)) =
      Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ∧
    AEMeasurable (fun z : Config × Slope => (latticeShift (Y z.1 z.2 (-1)) z.1, z.2))
      (Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)) ∧
    Measure.map (fun z : Config × Slope => (latticeShift (Y z.1 z.2 (-1)) z.1, z.2))
      (Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)) =
      Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)

/-- Statement of `ae_phi_nonneg_cocycle` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F548 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Y : Config → Slope → ℤ → Vertex}
    (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y)
    (φ : Config × Slope → ℝ)
    (_ : ∀ z : Config × Slope,
      φ z = O.Bp z.2 z.1 0 (Y z.1 z.2 1) - O.Bm z.2 z.1 0 (Y z.1 z.2 1)),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      0 ≤ φ (ω, ρ) ∧ ∀ M : ℕ,
        O.Bp ρ ω 0 (Y ω ρ (M : ℤ)) - O.Bm ρ ω 0 (Y ω ρ (M : ℤ)) =
          ∑ m ∈ Finset.range M, φ ((siteShift Y)^[m] (ω, ρ))

/-- Statement of `aemeasurable_phi_phiBack` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F875 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y)
    (φ ψ : Config × Slope → ℝ)
    (_ : ∀ z : Config × Slope,
      φ z = O.Bp z.2 z.1 0 (Y z.1 z.2 1) - O.Bm z.2 z.1 0 (Y z.1 z.2 1))
    (_ : ∀ z : Config × Slope,
      ψ z = O.Bp z.2 z.1 (Y z.1 z.2 (-1)) 0 - O.Bm z.2 z.1 (Y z.1 z.2 (-1)) 0),
    AEMeasurable φ (Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)) ∧
      AEMeasurable ψ (Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R))

/-- Statement of `ae_jump_eq_zero_of_summable` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F549 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y)
    (φ : Config × Slope → ℝ)
    (_ : ∀ z : Config × Slope,
      φ z = O.Bp z.2 z.1 0 (Y z.1 z.2 1) - O.Bm z.2 z.1 0 (Y z.1 z.2 1)),
    ∀ᵐ z ∂Q₀, z ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      Summable (fun m : ℕ => φ ((siteShift Y)^[m] z)) →
        ∀ m : ℕ, O.Bp z.2 z.1 0 (Y z.1 z.2 (m : ℤ)) = O.Bm z.2 z.1 0 (Y z.1 z.2 (m : ℤ))

/-- Statement of `ae_tight_along_oneSided_of_zero_jumps` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F550 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ H₁ : ℕ, 1 ≤ H₁ → coneHeight C J ω 0 ≤ ((H₁ : ℝ) : EReal) →
      ∀ ρ ∈ slopeSet P ∩ J.int μ,
        (∀ y : ℕ → Vertex, (∀ m, (y m).2 = 0 ∧ (ell (H₁ : ℝ) : ℤ) ≤ (y m).1 ∧
            coneHeight C J ω (y m) ≤ ((H₁ : ℝ) : EReal)) →
          Tendsto (fun m => (y m).1) atTop atTop →
          (∀ m, O.Bp ρ ω 0 (y m) = O.Bm ρ ω 0 (y m)) →
            ∀ n : ℕ, O.Bm ρ ω 0 (O.Gp ρ ω 0 n) = (passageTime ω 0 (O.Gp ρ ω 0 n) : ℝ) ∧
              O.Bp ρ ω 0 (O.Gp ρ ω 0 n) = (passageTime ω 0 (O.Gp ρ ω 0 n) : ℝ)) ∧
        (∀ w : ℕ → Vertex, (∀ m, (w m).2 = 0 ∧ (w m).1 ≤ -(ell (H₁ : ℝ) : ℤ) ∧
            coneHeight C J ω (w m) ≤ ((H₁ : ℝ) : EReal)) →
          Tendsto (fun m => (w m).1) atTop atBot →
          (∀ m, O.Bp ρ ω (w m) 0 = O.Bm ρ ω (w m) 0) →
            ∀ n : ℕ, O.Bp ρ ω 0 (O.Gm ρ ω 0 n) = (passageTime ω 0 (O.Gm ρ ω 0 n) : ℝ) ∧
              O.Bm ρ ω 0 (O.Gm ρ ω 0 n) = (passageTime ω 0 (O.Gm ρ ω 0 n) : ℝ))

/-- Statement of `ae_exists_bin_prefix_of_mem_palmIntPlus` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F551 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ q₀ ∈ Qbi₀ ω 0 (J.int μ),
      BusemannLinearTo ω (fun n : ℕ => q₀ n) ρ →
      (fun n : ℕ => q₀ n) ∉ ({O.Gp ρ ω 0, O.Gm ρ ω 0} : Set Ray) →
        ∃ (α₀ β₀ : Slope) (k₀ : ℕ), IsRationalBin μ Q J α₀ β₀ ∧
          bigeoSlopes ω 0 ∩ J.openBin μ α₀ β₀ = {ρ} ∧ 1 ≤ k₀ ∧
          ∀ q ∈ Qbi ω 0 (J.openBin μ α₀ β₀) (PartD.pathPrefix (fun n : ℕ => q₀ n) k₀),
            BusemannLinearTo ω (fun n : ℕ => q n) ρ ∧
            cutLT C J ω 0 (O.Gp ρ ω 0) (fun n : ℕ => q n) ∧
            cutLT C J ω 0 (fun n : ℕ => q n) (O.Gm ρ ω 0) ∧
            ∀ j i : ℕ, k₀ ≤ j → q j ≠ O.Gp ρ ω 0 i ∧ q j ≠ O.Gm ρ ω 0 i

/-- Statement of `ae_busemann_neg_lt_passageTime` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F552 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ g ∈ labelRays ω 0 ρ,
      ∃ R₀ : ℕ, ∀ n : ℕ, R₀ ≤ n → C.B (-J.ρl) ω 0 (g n) < (passageTime ω 0 (g n) : ℝ)

/-- Statement of `busemann_eq_passageTime_of_four_end` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F553 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ smoothSlopes μ (slopeSet P) Q ∩ J.int μ, ∀ g ∈ rays ω 0,
      BusemannLinearTo ω g ρ → ∀ z : Vertex,
        O.Bp ρ ω 0 z = (passageTime ω 0 z : ℝ) → O.Bm ρ ω 0 z = (passageTime ω 0 z : ℝ) →
        C.B (-J.ρl) ω 0 z < (passageTime ω 0 z : ℝ) →
          ∀ B : Vertex → Vertex → ℝ, IsBusemann ω g B → B 0 z = (passageTime ω 0 z : ℝ)

/-- Statement of `detourInfty_eq_zero_of_tight` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F554 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ (I : Set Slope) (Pstar : List Vertex) (g : Ray),
      (g = O.Gp ρ ω 0 ∨ g = O.Gm ρ ω 0) → 1 ≤ Pstar.length →
      Pstar ≠ PartD.pathPrefix g Pstar.length →
        ∀ (q : ℤ → Vertex) (hq : q ∈ Qbi ω 0 I Pstar),
          (∃ R₀ : ℕ, ∀ n : ℕ, R₀ ≤ n → ∀ B : Vertex → Vertex → ℝ,
            IsBusemann ω (fun k : ℕ => q k) B → B 0 (g n) = (passageTime ω 0 (g n) : ℝ)) →
            detourInfty ω q (Qbi.isBigeodesic hq) Pstar.length = 0

/-- Statement of `measure_summable_set_eq_zero` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F555 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y)
    (φ : Config × Slope → ℝ)
    (_ : ∀ z : Config × Slope,
      φ z = O.Bp z.2 z.1 0 (Y z.1 z.2 1) - O.Bm z.2 z.1 0 (Y z.1 z.2 1)),
    Q₀ {z | z ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Summable (fun m : ℕ => φ ((siteShift Y)^[m] z))} = 0

/-- Statement of `ae_phiBack_nonneg_cocycle` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F872 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Y : Config → Slope → ℤ → Vertex}
    (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y)
    (ψ : Config × Slope → ℝ)
    (_ : ∀ z : Config × Slope,
      ψ z = O.Bp z.2 z.1 (Y z.1 z.2 (-1)) 0 - O.Bm z.2 z.1 (Y z.1 z.2 (-1)) 0),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      0 ≤ ψ (ω, ρ) ∧ ∀ M : ℕ,
        O.Bp ρ ω (Y ω ρ (-(M : ℤ))) 0 - O.Bm ρ ω (Y ω ρ (-(M : ℤ))) 0 =
          ∑ m ∈ Finset.range M,
            ψ ((fun z : Config × Slope => (latticeShift (Y z.1 z.2 (-1)) z.1, z.2))^[m] (ω, ρ))

/-- Statement of `ae_backward_jump_eq_zero_of_summable` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F873 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y)
    (ψ : Config × Slope → ℝ)
    (_ : ∀ z : Config × Slope,
      ψ z = O.Bp z.2 z.1 (Y z.1 z.2 (-1)) 0 - O.Bm z.2 z.1 (Y z.1 z.2 (-1)) 0),
    ∀ᵐ z ∂Q₀, z ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      Summable (fun m : ℕ =>
        ψ ((fun z : Config × Slope => (latticeShift (Y z.1 z.2 (-1)) z.1, z.2))^[m] z)) →
        ∀ m : ℕ, O.Bp z.2 z.1 (Y z.1 z.2 (-(m : ℤ))) 0 = O.Bm z.2 z.1 (Y z.1 z.2 (-(m : ℤ))) 0

/-- Statement of `measure_summable_backward_set_eq_zero` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F874 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y)
    (ψ : Config × Slope → ℝ)
    (_ : ∀ z : Config × Slope,
      ψ z = O.Bp z.2 z.1 (Y z.1 z.2 (-1)) 0 - O.Bm z.2 z.1 (Y z.1 z.2 (-1)) 0),
    Q₀ {z | z ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Summable (fun m : ℕ =>
        ψ ((fun z : Config × Slope => (latticeShift (Y z.1 z.2 (-1)) z.1, z.2))^[m] z))} = 0

/-- Statement of `ae_tendsto_backward_jumps` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F556 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y),
    ∀ᵐ z ∂Q₀, z ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      Tendsto (fun m : ℕ => O.Bp z.2 z.1 (Y z.1 z.2 (-(m : ℤ))) 0 -
        O.Bm z.2 z.1 (Y z.1 z.2 (-(m : ℤ))) 0) atTop atTop

/-- Statement of `ae_tendsto_jumps_atTop` (`Obligations/JumpDiverge.lean`). -/
abbrev Stmt.F557 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {Y : Config → Slope → ℤ → Vertex}
    (_ : IsIntSiteData μ C J t₀ (H₀ : ℝ) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) Y),
    ∀ᵐ z ∂Q₀, z ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      Tendsto (fun m : ℕ => O.Bp z.2 z.1 0 (Y z.1 z.2 (m : ℤ)) -
        O.Bm z.2 z.1 0 (Y z.1 z.2 (m : ℤ))) atTop atTop ∧
      Tendsto (fun m : ℕ => O.Bp z.2 z.1 (Y z.1 z.2 (-(m : ℤ))) 0 -
        O.Bm z.2 z.1 (Y z.1 z.2 (-(m : ℤ))) 0) atTop atTop

end AhlbergHoffman.A2.PartF
