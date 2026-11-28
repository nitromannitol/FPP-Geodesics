/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartE.Core.Weight
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Infra.Planar.Line
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/-!
# Statements of `Obligations/MarkedDrift.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/MarkedDrift.lean`,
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

/-- Statement: each part `Σ_var^{(ι)}` of the split is null-measurable and invariant under `S` and
`S⁻¹`, and on `Σ_var^{(-)}` both `t^-` and `t^+` lie in `D_-(ω, ρ)`. -/
abbrev Stmt.F835 : Prop :=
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
    (∀ ι : Bool, NullMeasurableSet (markedSplit P μ C J O Ms Xb D G ι) M ∧
        ∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), ((markedStep D ξ ∈ markedSplit P μ C J O Ms Xb D G ι ↔ ξ ∈ markedSplit P μ C J O Ms Xb D G ι) ∧
          (markedBack D ξ ∈ markedSplit P μ C J O Ms Xb D G ι ↔ ξ ∈ markedSplit P μ C J O Ms Xb D G ι))) ∧
      ∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), ξ ∈ markedSplitMinus P μ C J O Ms Xb D G →
        ∀ (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
          (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty),
          tMinus C J O ξ.ω ξ.ρ ξ.t hl ∈ D.divMinus C J O ξ.ω ξ.ρ ∧
            tPlus D C J O ξ.ω ξ.ρ ξ.t hu ∈ D.divMinus C J O ξ.ω ξ.ρ

/-- Statement: some `ι ∈ {+, -}` has `M_var(Σ_var^{(ι)}) > 0`, and then
`P_ι = M_var(· | Σ_var^{(ι)})` is a probability measure with `π_Ω # P_ι ≪ P`. -/
abbrev Stmt.F836 : Prop :=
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
    {G : MarkedArrows} (_ : IsMarkedGraph P μ C J O Ms Xb D G)
    {M : Measure (MarkedState D)} (_ : IsMarkedCurrent P μ J O Ms Xb D M),
    ∃ ι : Bool, 0 < markedMeasure P μ J O Ms Xb D M (markedSplit P μ C J O Ms Xb D G ι) ∧ IsProbabilityMeasure (markedSplitMeasure P μ C J O Ms Xb D G M ι) ∧
      Measure.map (fun ξ : MarkedState D => ξ.ω) (markedSplitMeasure P μ C J O Ms Xb D G M ι) ≪ P

/-- Statement: `M_var`-almost surely on `Σ_var^{(ι)}`, `B_ref(x, z) - b_{ρ,u}(x, z) → +∞` as `z` runs
along `G_ref(x)`, for every vertex `x` and `u ∈ {t^-, t^+}`. -/
abbrev Stmt.F837 : Prop :=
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
    ∀ ι : Bool, ∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), ξ ∈ markedSplit P μ C J O Ms Xb D G ι →
      ∀ (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
        (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) (x : Vertex),
        divergesAlong (refRay O ι ξ.ρ ξ.ω x) (fun z => refCocycle O ι ξ.ρ ξ.ω x z - D.b ξ.ω ξ.ρ (tMinus C J O ξ.ω ξ.ρ ξ.t hl) x z) ∧
        divergesAlong (refRay O ι ξ.ρ ξ.ω x) (fun z => refCocycle O ι ξ.ρ ξ.ω x z - D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) x z)

/-- Statement: `M_var`-almost surely on `Σ_var^{(ι)}`, neither `g_0^+` nor `g_0^-` coalesces with
`G_ref(0)`, and `(e⁺, e⁻, end(G_ref))` is in counterclockwise order. -/
abbrev Stmt.F838 : Prop :=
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
    ∀ ι : Bool, ∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), ξ ∈ markedSplit P μ C J O Ms Xb D G ι →
      ∀ (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
        (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty),
        ¬ Coalesce (markedRightRay C J O D G ξ 0 hl) (refRay O ι ξ.ρ ξ.ω 0) ∧
        ¬ Coalesce (markedLeftRay C J O D G ξ 0 hu) (refRay O ι ξ.ρ ξ.ω 0) ∧
        (ι = true → cutLT C J ξ.ω 0 (O.Gp ξ.ρ ξ.ω 0) (markedRightRay C J O D G ξ 0 hl)) ∧
        (ι = false → cutLT C J ξ.ω 0 (markedLeftRay C J O D G ξ 0 hu) (O.Gm ξ.ρ ξ.ω 0))

/-- Statement: for both `ι`, the drift satisfies `|f| ≤ 2 W_{K₂}(ω)` `M_var`-almost surely, it is
`M_var`-integrable with `∫ |f| dM_var ≤ 48 𝔼[W_{K₂}²]`, and `𝔼[W_{K₂}²] < ∞`. -/
abbrev Stmt.F839 : Prop :=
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
    ∀ ι : Bool, (∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), ∀ h : markedSideDomain C J O D false ξ,
        |markedDrift C J O D ι ξ h| ≤ 2 * PartE.boxWeight ξ.ω 2) ∧
      Integrable (fun η : MarkedState D => if h : markedSideDomain C J O D false η then markedDrift C J O D ι η h else 0) (markedMeasure P μ J O Ms Xb D M) ∧
      ∫⁻ ξ, ENNReal.ofReal |(fun ξ : MarkedState D => if h : markedSideDomain C J O D false ξ then markedDrift C J O D ι ξ h else 0) ξ| ∂(markedMeasure P μ J O Ms Xb D M) ≤
        48 * ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω 2) ^ 2 ∂P ∧
      ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω 2) ^ 2 ∂P < ⊤

/-- Statement: the Birkhoff sums of the drift `f` along `S⁻¹` telescope:
`∑_{j<N} f(S^{-j} χ) = (b_{ρ,t^+} - B_ref)(x̃_0^-, x̃_{-N}^-)`. -/
abbrev Stmt.F840 : Prop :=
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
    ∀ ι : Bool, ∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), ∀ (h : markedSideDomain C J O D false ξ) (N : ℕ),
      ∑ j ∈ Finset.range N, (if h' : markedSideDomain C J O D false ((markedBack D)^[j] ξ) then markedDrift C J O D ι ((markedBack D)^[j] ξ) h' else 0) =
        (D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t h) (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))) -
          refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))))

/-- Statement: `N⁻¹ (b_{ρ,t^+} - B_ref)(x̃_0^-, x̃_{-N}^-) → 0`, `M_var`-almost surely. -/
abbrev Stmt.F841 : Prop :=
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
    ∀ ι : Bool, ∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), ∀ h : markedSideDomain C J O D false ξ,
      Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) *
        (D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t h) (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))) -
          refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ)))))
        atTop (𝓝 0)

/-- Statement: the drift `f` has zero conditional mean given the invariant σ-algebra of `S⁻¹`,
`P_ι`-almost surely. -/
abbrev Stmt.F842 : Prop :=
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
    (ι : Bool) (T : MarkedState D → MarkedState D) (_ : Measurable T)
    (_ : T =ᵐ[markedSplitMeasure P μ C J O Ms Xb D G M ι] markedBack D),
    (markedSplitMeasure P μ C J O Ms Xb D G M ι)[(fun η : MarkedState D => if h : markedSideDomain C J O D false η then markedDrift C J O D ι η h else 0) | MeasurableSpace.invariants T] =ᵐ[markedSplitMeasure P μ C J O Ms Xb D G M ι] 0

/-- Statement: for `P_ι`-almost every `χ` there are `M(χ)` and infinitely many `N` with
`T(x̃_0^-, x̃_0^+) ≤ M(χ)`, `T(x̃_{-N}^-, x̃_{-N}^+) ≤ M(χ)` and `|(B_ref - b_{ρ,t^+})(x̃_0^-, x̃_{-N}^-)| < 1`. -/
abbrev Stmt.F843 : Prop :=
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
    ∀ ι : Bool, ∀ᵐ (ξ : MarkedState D) ∂(markedSplitMeasure P μ C J O Ms Xb D G M ι), ∀ h : markedSideDomain C J O D false ξ, ∃ Mχ : ℕ, ∃ᶠ N : ℕ in atTop, 1 ≤ N ∧
      (passageTime ξ.ω (markedXMinus D ξ 0) (markedXPlus D ξ 0) : ℝ) ≤ Mχ ∧
      (passageTime ξ.ω (markedXMinus D ξ (-(N : ℤ))) (markedXPlus D ξ (-(N : ℤ))) : ℝ) ≤ Mχ ∧
      |refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))) -
        D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t h) (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ)))| < 1

/-- Statement: the chord bound
`|(b_{ρ,t^+} - b_{ρ,t^-})(x̃_n^-, x̃_m^-)| ≤ 2 max(T(x̃_m^-, x̃_m^+), T(x̃_n^-, x̃_n^+))`, and its consequence
with the constant `4M + 1`. -/
abbrev Stmt.F844 : Prop :=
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
      (∀ (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
        (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) (m n : ℤ),
        |D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) (markedXMinus D ξ n) (markedXMinus D ξ m) -
          D.b ξ.ω ξ.ρ (tMinus C J O ξ.ω ξ.ρ ξ.t hl) (markedXMinus D ξ n) (markedXMinus D ξ m)| ≤
          2 * max (passageTime ξ.ω (markedXMinus D ξ m) (markedXPlus D ξ m) : ℝ)
            (passageTime ξ.ω (markedXMinus D ξ n) (markedXPlus D ξ n) : ℝ)) ∧
      ∀ (ι : Bool) (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
        (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) (Mm : ℝ) (N : ℕ), 0 ≤ Mm →
        (passageTime ξ.ω (markedXMinus D ξ 0) (markedXPlus D ξ 0) : ℝ) ≤ Mm →
        (passageTime ξ.ω (markedXMinus D ξ (-(N : ℤ))) (markedXPlus D ξ (-(N : ℤ))) : ℝ) ≤ Mm →
        |refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))) -
          D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ)))| < 1 →
        |refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))) -
          D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ)))| ≤ 4 * Mm + 1 ∧
        |refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) (markedXPlus D ξ (-(N : ℤ))) -
          D.b ξ.ω ξ.ρ (tMinus C J O ξ.ω ξ.ρ ξ.t hl) (markedXMinus D ξ 0) (markedXPlus D ξ (-(N : ℤ)))| ≤ 4 * Mm + 1

/-- Statement: on `Σ_var^{(ι)}`, the ray `G_ref(x̃_0^-)` meets each `Λ_m` in finitely many vertices,
and its tail lies on the left of `Λ_m`. -/
abbrev Stmt.F845 : Prop :=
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
    ∀ ι : Bool, ∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), ξ ∈ markedSplit P μ C J O Ms Xb D G ι →
      ∀ (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
        (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) (m : ℤ) (Λ : ℤ → Vertex), (∀ k : ℤ, Λ k = if 0 ≤ k then markedLeftRay C J O D G ξ m hu k.toNat else markedRightRay C J O D G ξ m hl (-k - 1).toNat) →
        (Set.range (refRay O ι ξ.ρ ξ.ω (markedXMinus D ξ 0)) ∩ Set.range Λ).Finite ∧
        ∀ᶠ k : ℕ in atTop, Planar.IsLeftOf Λ (refRay O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) k)

/-- Statement: on `Σ_var^{(ι)}`, for every `N ≥ 1` the ray `G_ref(x̃_0^-)` has a vertex on `g_{-N}^-`
or on `g_{-N}^+`. -/
abbrev Stmt.F846 : Prop :=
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
    ∀ ι : Bool, ∀ᵐ (ξ : MarkedState D) ∂(markedMeasure P μ J O Ms Xb D M), ξ ∈ markedSplit P μ C J O Ms Xb D G ι → ∀ N : ℕ, 1 ≤ N →
      ∃ (σ : Bool) (h : markedSideDomain C J O D σ ξ),
        ∃ w ∈ Set.range (refRay O ι ξ.ρ ξ.ω (markedXMinus D ξ 0)),
          w ∈ Set.range (markedSideRay C J O D G σ ξ (-(N : ℤ)) h)

/-- Statement: `P_ι`-almost surely, for some sign `σ`, some vertex lies on `g_{-N}^σ` for infinitely
many `N`. -/
abbrev Stmt.F847 : Prop :=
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
    ∀ ι : Bool, ∀ᵐ (ξ : MarkedState D) ∂(markedSplitMeasure P μ C J O Ms Xb D G M ι), ∃ (σ : Bool) (z : Vertex), ∃ᶠ N : ℕ in atTop,
      ∃ h : markedSideDomain C J O D σ ξ, z ∈ Set.range (markedSideRay C J O D G σ ξ (-(N : ℤ)) h)

end AhlbergHoffman.A2.PartF
