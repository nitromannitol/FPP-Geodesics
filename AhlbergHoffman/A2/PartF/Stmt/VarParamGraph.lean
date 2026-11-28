/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2

/-!
# Statements of `Obligations/VarParamGraph.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/VarParamGraph.lean`,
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

/-- Statement of `exists_borel_domain_jumpSetIntPlus` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F735 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (_ : MeasurableSet Xint),
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1}

/-- Statement of `measurableSet_cylEndInterval_nonempty` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F753 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O)
    (Ms : ℝ) (Xint : Set (Config × Slope)) (_ : MeasurableSet Xint),
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} ∧
      ∀ (y : Vertex) (P₁ : List Vertex),
        MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1 ∧
          P₁ ≠ PartD.pathPrefix (C.G J.rStar p.1 y) P₁.length ∧
          (PartD.cyl p.1 y P₁ ∩ endInterval C J O p.1 y p.2).Nonempty}

/-- Statement of `exists_measurable_isCutMin_isCutMax_cyl` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F754 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O)
    (Ms : ℝ) (Xint : Set (Config × Slope)) (_ : MeasurableSet Xint),
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} ∧
      ∀ (y : Vertex) (P₁ : List Vertex), ∃ gmin gmax : Config → Slope → Ray,
        (∀ n, Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
          p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => gmin p.1.1 p.1.2 n)) ∧
        (∀ n, Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
          p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => gmax p.1.1 p.1.2 n)) ∧
        ∀ ω ∈ E, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
          P₁ ≠ PartD.pathPrefix (C.G J.rStar ω y) P₁.length →
          (PartD.cyl ω y P₁ ∩ endInterval C J O ω y ρ).Nonempty →
            IsCutMin C J ω y (PartD.cyl ω y P₁ ∩ endInterval C J O ω y ρ) (gmin ω ρ) ∧
            IsCutMax C J ω y (PartD.cyl ω y P₁ ∩ endInterval C J O ω y ρ) (gmax ω ρ)

/-- Statement of `ae_eq_of_isCutMin_isCutMax` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F755 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (S : Set Ray) (γ γ' : Ray), γ ∈ rays ω x → γ' ∈ rays ω x →
      (IsCutMin C J ω x S γ → IsCutMin C J ω x S γ' → γ = γ') ∧
      (IsCutMax C J ω x S γ → IsCutMax C J ω x S γ' → γ = γ')

/-- Statement of `exists_borel_enumeration_varFamily` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F736 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (_ : MeasurableSet Xint),
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} ∧
      ∃ (g : ℕ → Config → Slope → Ray) (y : ℕ → Vertex),
        (∀ k ω ρ, g k ω ρ 0 = y k) ∧
        (∀ k n, Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
          p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => g k p.1.1 p.1.2 n)) ∧
        ∀ ω ∈ E, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, varFamily C J O ω ρ = range (fun k => g k ω ρ)

/-- Statement of `measurable_varLength` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F737 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (_ : MeasurableSet Xint),
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} ∧
      Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} =>
        varLength C J O p.1.1 p.1.2)

/-- Statement of `measurable_tMinus_tPlus_varNodes` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F738 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (_ : MeasurableSet Xint),
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        q.2.2 ∈ varNodes C J O q.1 q.2.1} ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal} ∧
      Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
          q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal} =>
        sSup (varNodes C J O q.1.1 q.1.2.1 ∩ Icc 0 q.1.2.2)) ∧
      Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
          q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal} =>
        sInf (varNodes C J O q.1.1 q.1.2.1 ∩ Icc q.1.2.2 (varLength C J O q.1.1 q.1.2.1).toReal))

/-- Statement of `measurable_marked_cocycle` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F739 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (_ : MeasurableSet Xint)
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)} ∧
      ∀ x y : Vertex, Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
          q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)} =>
        D.b q.1.1 q.1.2.1 q.1.2.2 x y)

/-- Statement of `measurableSet_divPlus_divMinus` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F740 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (_ : MeasurableSet Xint)
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        q.2.2 ∈ D.divPlus C J O q.1 q.2.1} ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        q.2.2 ∈ D.divMinus C J O q.1 q.2.1}

/-- Statement of `marked_covariant_tMinus_tPlus_div` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F741 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ t ∈ Icc 0 (D.L ω ρ),
      sSup (varNodes C J O (latticeShift z ω) ρ ∩ Icc 0 (rParam (D.lAt ρ) (D.bAt ρ) ω z t)) =
          rParam (D.lAt ρ) (D.bAt ρ) ω z (sSup (varNodes C J O ω ρ ∩ Icc 0 t)) ∧
      sInf (varNodes C J O (latticeShift z ω) ρ ∩
          Icc (rParam (D.lAt ρ) (D.bAt ρ) ω z t) (D.L (latticeShift z ω) ρ)) =
          rParam (D.lAt ρ) (D.bAt ρ) ω z (sInf (varNodes C J O ω ρ ∩ Icc t (D.L ω ρ))) ∧
      rParam (D.lAt ρ) (D.bAt ρ) ω z '' D.divPlus C J O ω ρ = D.divPlus C J O (latticeShift z ω) ρ ∧
      rParam (D.lAt ρ) (D.bAt ρ) ω z '' D.divMinus C J O ω ρ = D.divMinus C J O (latticeShift z ω) ρ

/-- Statement of `measurable_marked_derivative_objects` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F742 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (_ : MeasurableSet Xint)
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1} ∧
      (∀ e : EdgeIndex, Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
          q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ 0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1} =>
        deriv (fun r => edgeValue (D.b q.1.1 q.1.2.1 r) e) q.1.2.2)) ∧
      (∀ x : Vertex, Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
          q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ 0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1} =>
        Profile (D.bAt q.1.2.1) q.1.1 q.1.2.2 x)) ∧
      (∀ z : Vertex, Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
          q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ 0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1} =>
        mShift (D.bAt q.1.2.1) q.1.1 z q.1.2.2))

/-- Statement of `measurable_marked_rParam_goodTimes` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F743 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (_ : MeasurableSet Xint)
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)} ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1} ∧
      (∀ z : Vertex, Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
          q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)} =>
        rParam (D.lAt q.1.2.1) (D.bAt q.1.2.1) q.1.1 z q.1.2.2)) ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1 ∧ q.2.2 ∈ D.goodTimes q.1 q.2.1}

/-- Statement of `marked_linear_and_tight_rays_in_endInterval` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F744 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ u ∈ Icc 0 (D.L ω ρ), ∀ x : Vertex,
      (∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ z : Vertex, N ≤ ‖toPlane z‖ →
        |D.b ω ρ u x (x + z) - ρ (toPlane z)| ≤ ε * ‖toPlane z‖) ∧
      ∀ γ ∈ tightRaysFrom ω (D.b ω ρ u) x, γ ∈ labelRays ω x ρ ∧ γ ∈ endInterval C J O ω x ρ

/-- Statement of `exists_tightRay_of_mem_varNodes` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F745 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ u ∈ varNodes C J O ω ρ, ∀ x : Vertex,
      (tightRaysFrom ω (D.b ω ρ u) x).Nonempty

/-- Statement of `exists_isMarkedGraph` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F746 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∃ G : MarkedArrows, IsMarkedGraph P μ C J O Ms Xint D G

/-- Statement of `marked_graph_covariant_tight` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F747 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D) (G : MarkedArrows)
    (_ : IsMarkedGraph P μ C J O Ms Xint D G) (z : Vertex),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ u ∈ varNodes C J O ω ρ, ∀ x : Vertex,
      G (latticeShift z ω) ρ (rParam (D.lAt ρ) (D.bAt ρ) ω z u) x = G ω ρ u (x + z) ∧
      markedRay G ω ρ u x ∈ tightRaysFrom ω (D.b ω ρ u) x ∧ markedRay G ω ρ u x ∈ endInterval C J O ω x ρ

/-- Statement of `measurable_marked_graph` (`Obligations/VarParamGraph.lean`). -/
abbrev Stmt.F748 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (_ : MeasurableSet Xint)
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D) (G : MarkedArrows)
    (_ : IsMarkedGraph P μ C J O Ms Xint D G),
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        q.2.2 ∈ varNodes C J O q.1 q.2.1} ∧
      ∀ x : Vertex, (Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
          q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ varNodes C J O q.1 q.2.1} =>
        G q.1.1 q.1.2.1 q.1.2.2 x)) ∧
        ∀ n : ℕ, Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
          q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ varNodes C J O q.1 q.2.1} =>
          markedRay G q.1.1 q.1.2.1 q.1.2.2 x n)

end AhlbergHoffman.A2.PartF
