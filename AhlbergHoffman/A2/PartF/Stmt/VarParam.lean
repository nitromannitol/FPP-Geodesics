/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2

/-!
# Statements of `Obligations/VarParam.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/VarParam.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- Statement of `countable_covariant_varFamily` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F703 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)),
    (∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, (varFamily C J O ω ρ).Countable) ∧
    ∀ z : Vertex, ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ g : Ray,
      g ∈ varFamily C J O (latticeShift z ω) ρ ↔ (fun n => g n + z) ∈ varFamily C J O ω ρ

/-- Statement of `varValue_oneSided_eq` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F704 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ y : Vertex,
      varValue C J O ω ρ (O.Gp ρ ω y) = 0 ∧ varValue C J O ω ρ (O.Gm ρ ω y) = varLength C J O ω ρ

/-- Statement of `sum_varLength_le` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F705 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)),
    ∀ᵐ ω ∂P, ∑' ρ : jumpSetIntPlus P μ J O Ms Xint ω, varLength C J O ω ρ ≤
      ENNReal.ofReal (4 * ∑' e : EdgeIndex, edgeCoeff e *
        (if e.2 = 0 then (ω (hEdge e.1) : ℝ) else (ω (vEdge e.1) : ℝ)))

/-- Statement of `varNodes_endpoints_mem` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F707 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, varLength C J O ω ρ ≠ ⊤ ∧
      varNodes C J O ω ρ ⊆ Icc 0 (varLength C J O ω ρ).toReal ∧ 0 ∈ varNodes C J O ω ρ ∧
      (varLength C J O ω ρ).toReal ∈ varNodes C J O ω ρ

/-- Statement of `marked_length_eq_toReal_varLength` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F708 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      D.L ω ρ = (varLength C J O ω ρ).toReal ∧ varNodes C J O ω ρ ⊆ Icc 0 (D.L ω ρ) ∧
      0 ∈ varNodes C J O ω ρ ∧ D.L ω ρ ∈ varNodes C J O ω ρ ∧
      ∀ t ∈ Icc 0 (D.L ω ρ), (varNodes C J O ω ρ ∩ Icc 0 t).Nonempty ∧
        (varNodes C J O ω ρ ∩ Icc t (D.L ω ρ)).Nonempty

/-- Statement of `exists_bigeodesic_strictly_between` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F749 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O)
    {t₀ H₀ : ℝ} (Ms : ℝ) (Xint : Set (Config × Slope))
    (_ : Xint ⊆ palmIntPlus μ C J t₀ H₀ O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∃ (v : Vertex) (q : ℤ → Vertex),
      q 0 = v ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ BusemannLinearTo ω (fun n : ℕ => q n) ρ ∧
      cutLT C J ω v (O.Gp ρ ω v) (fun n : ℕ => q n) ∧ cutLT C J ω v (fun n : ℕ => q n) (O.Gm ρ ω v)

/-- Statement of `exists_extremal_cylinder_rays_mem_varFamily` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F750 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O)
    (Ms : ℝ) (Xint : Set (Config × Slope)),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      ∀ (v : Vertex) (q : ℤ → Vertex), q 0 = v → Function.Injective q → IsBigeodesic ω q →
        BusemannLinearTo ω (fun n : ℕ => q n) ρ → cutLT C J ω v (O.Gp ρ ω v) (fun n : ℕ => q n) →
        cutLT C J ω v (fun n : ℕ => q n) (O.Gm ρ ω v) →
        ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
          IsAdmissibleCyl C J O ω v ρ (PartD.pathPrefix (fun n : ℕ => q n) m) ∧
          (∃ g ∈ varFamily C J O ω ρ,
            IsCutMax C J ω v (PartD.cyl ω v (PartD.pathPrefix (fun n : ℕ => q n) m)) g) ∧
          ∃ g ∈ varFamily C J O ω ρ,
            IsCutMin C J ω v (PartD.cyl ω v (PartD.pathPrefix (fun n : ℕ => q n) m)) g

/-- Statement of `exists_varValue_mem_Ioo_or_isBusemann_Bm` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F751 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O)
     {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (Xint : Set (Config × Slope)),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      ∀ (v : Vertex) (q : ℤ → Vertex), q 0 = v → Function.Injective q → IsBigeodesic ω q →
        BusemannLinearTo ω (fun n : ℕ => q n) ρ → cutLT C J ω v (O.Gp ρ ω v) (fun n : ℕ => q n) →
        cutLT C J ω v (fun n : ℕ => q n) (O.Gm ρ ω v) →
        (∃ g ∈ varFamily C J O ω ρ,
          0 < varValue C J O ω ρ g ∧ varValue C J O ω ρ g < varLength C J O ω ρ) ∨
        IsBusemann ω (fun n : ℕ => q n) (O.Bm ρ ω)

/-- Statement of `exists_varValue_mem_Ioo_or_isBusemann_Bp` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F752 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O)
     {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (Xint : Set (Config × Slope)),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      ∀ (v : Vertex) (q : ℤ → Vertex), q 0 = v → Function.Injective q → IsBigeodesic ω q →
        BusemannLinearTo ω (fun n : ℕ => q n) ρ → cutLT C J ω v (O.Gp ρ ω v) (fun n : ℕ => q n) →
        cutLT C J ω v (fun n : ℕ => q n) (O.Gm ρ ω v) →
        (∃ g ∈ varFamily C J O ω ρ,
          0 < varValue C J O ω ρ g ∧ varValue C J O ω ρ g < varLength C J O ω ρ) ∨
        IsBusemann ω (fun n : ℕ => q n) (O.Bp ρ ω)

/-- Statement of `exists_mem_varNodes_Ioo` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F709 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀) {H₀ : ℝ}
    (Xint : Set (Config × Slope)) (_ : Xint ⊆ palmIntPlus μ C J t₀ H₀ O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      (varNodes C J O ω ρ ∩ Ioo 0 (varLength C J O ω ρ).toReal).Nonempty

/-- Statement of `exists_isMarkedVarParam` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F710 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)),
    ∃ D : MarkedVarData, IsMarkedVarParam P μ C J O Ms Xint D

/-- Statement of `marked_additive_dominated_lipschitz` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F711 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ t ∈ Icc 0 (D.L ω ρ),
      Additive (D.b ω ρ t) ∧ (∀ x y : Vertex, |D.b ω ρ t x y| ≤ (passageTime ω x y : ℝ)) ∧
      ∀ s ∈ Icc 0 (D.L ω ρ), ∀ e : EdgeIndex,
        |edgeValue (D.b ω ρ s) e - edgeValue (D.b ω ρ t) e| ≤ (edgeCoeff e)⁻¹ * |s - t|

/-- Statement of `marked_endpoint_cocycles` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F712 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      D.b ω ρ 0 = O.Bp ρ ω ∧ D.b ω ρ (D.L ω ρ) = O.Bm ρ ω

/-- Statement of `marked_variation_identity` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F713 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ D.L ω ρ →
      ENNReal.ofReal (t - s) = ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff e) *
        eVariationOn (fun r => edgeValue (D.b ω ρ r) e) (Icc s t)

/-- Statement of `marked_goodTimes_full_measure` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F714 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      volume (Ioo 0 (D.L ω ρ) \ D.goodTimes ω ρ) = 0 ∧
      ∀ e : EdgeIndex, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ D.L ω ρ →
        eVariationOn (fun r => edgeValue (D.b ω ρ r) e) (Icc s t) =
          ENNReal.ofReal (∫ v in s..t, |deriv (fun r => edgeValue (D.b ω ρ r) e) v|)

/-- Statement of `marked_profile_eq_along_tight` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F715 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      ∀ t ∈ D.goodTimes ω ρ ∩ varNodes C J O ω ρ, ∀ x y : Vertex, grid.Adj x y →
        D.b ω ρ t x y = (passageTime ω x y : ℝ) →
          Profile (D.bAt ρ) ω t y = Profile (D.bAt ρ) ω t x

/-- Statement of `marked_profile_on_gap` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F716 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ l r : ℝ,
      (l = 0 ∨ l ∈ varNodes C J O ω ρ) → (r = D.L ω ρ ∨ r ∈ varNodes C J O ω ρ) → l < r →
      Ioo l r ⊆ Ioo 0 (D.L ω ρ) \ varNodes C J O ω ρ → ∀ t ∈ Ioo l r ∩ D.goodTimes ω ρ,
        (∀ x : Vertex, Profile (D.bAt ρ) ω t x = (D.b ω ρ r 0 x - D.b ω ρ l 0 x) / (r - l)) ∧
        ∀ x y : Vertex, grid.Adj x y →
          (D.b ω ρ r x y = (passageTime ω x y : ℝ) → Profile (D.bAt ρ) ω t x ≤ Profile (D.bAt ρ) ω t y) ∧
          (D.b ω ρ l x y = (passageTime ω x y : ℝ) → Profile (D.bAt ρ) ω t y ≤ Profile (D.bAt ρ) ω t x)

/-- Statement of `marked_sum_integral_abs_profile_sub_le` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F717 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ x y : Vertex, ∑' ρ : jumpSetIntPlus P μ J O Ms Xint ω,
      ∫⁻ t in Ioo 0 (D.L ω ρ), ENNReal.ofReal |Profile (D.bAt ρ) ω t y - Profile (D.bAt ρ) ω t x| ≤
        ENNReal.ofReal (4 * (passageTime ω x y : ℝ))

/-- Statement of `marked_integral_profile_sub_eq` (`Obligations/VarParam.lean`). -/
abbrev Stmt.F718 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ x y : Vertex,
      ∫ t in (0 : ℝ)..D.L ω ρ, (Profile (D.bAt ρ) ω t y - Profile (D.bAt ρ) ω t x) =
        O.Bm ρ ω x y - O.Bp ρ ω x y

end AhlbergHoffman.A2.PartF
