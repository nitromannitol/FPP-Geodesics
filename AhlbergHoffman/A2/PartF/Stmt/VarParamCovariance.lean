/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2

/-!
# Statements of `Obligations/VarParamCovariance.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/VarParamCovariance.lean`,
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

/-- Statement of `marked_rParam_bilipschitz` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F719 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      (∀ᵐ t ∂(volume.restrict (Ioo 0 (D.L ω ρ))),
        ((2 : ℝ) ^ (z.1.natAbs + z.2.natAbs))⁻¹ ≤ mShift (D.bAt ρ) ω z t ∧
          mShift (D.bAt ρ) ω z t ≤ (2 : ℝ) ^ (z.1.natAbs + z.2.natAbs)) ∧
      BijOn (rParam (D.lAt ρ) (D.bAt ρ) ω z) (Icc 0 (D.L ω ρ)) (Icc 0 (D.L (latticeShift z ω) ρ)) ∧
      ∀ s ∈ Icc 0 (D.L ω ρ), ∀ t ∈ Icc 0 (D.L ω ρ), s ≤ t →
        ((2 : ℝ) ^ (z.1.natAbs + z.2.natAbs))⁻¹ * (t - s) ≤
            rParam (D.lAt ρ) (D.bAt ρ) ω z t - rParam (D.lAt ρ) (D.bAt ρ) ω z s ∧
          rParam (D.lAt ρ) (D.bAt ρ) ω z t - rParam (D.lAt ρ) (D.bAt ρ) ω z s ≤
            (2 : ℝ) ^ (z.1.natAbs + z.2.natAbs) * (t - s)

/-- Statement of `marked_rParam_comp` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F720 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D) (z w : Vertex),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ t ∈ Icc 0 (D.L ω ρ),
      rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) w (rParam (D.lAt ρ) (D.bAt ρ) ω z t) =
        rParam (D.lAt ρ) (D.bAt ρ) ω (z + w) t

/-- Statement of `marked_varValue_shift` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F721 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ g ∈ varFamily C J O ω ρ, ∀ t : ℝ, 0 ≤ t →
      varValue C J O ω ρ g = ENNReal.ofReal t →
        varValue C J O (latticeShift z ω) ρ (fun n => g n - z) =
          ENNReal.ofReal (rParam (D.lAt ρ) (D.bAt ρ) ω z t)

/-- Statement of `marked_rParam_image_varNodes` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F722 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      rParam (D.lAt ρ) (D.bAt ρ) ω z '' varNodes C J O ω ρ = varNodes C J O (latticeShift z ω) ρ

/-- Statement of `marked_b_covariant` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F723 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ t ∈ Icc 0 (D.L ω ρ), ∀ x y : Vertex,
      D.b (latticeShift z ω) ρ (rParam (D.lAt ρ) (D.bAt ρ) ω z t) x y = D.b ω ρ t (x + z) (y + z)

/-- Statement of `marked_rParam_image_goodTimes` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F724 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      rParam (D.lAt ρ) (D.bAt ρ) ω z '' D.goodTimes ω ρ = D.goodTimes (latticeShift z ω) ρ

/-- Statement of `marked_transAt_of_mem_goodTimes` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F725 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ t ∈ D.goodTimes ω ρ,
      Cur.TransAt (D.lAt ρ) (D.bAt ρ) z ω t

/-- Statement of `marked_lintegral_markedShift` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F726 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex)
    (f : Config × Slope × ℝ × ℝ → ℝ≥0∞) (_ : Measurable f),
    (∫⁻ ω, (∑' ρ : jumpSetIntPlus P μ J O Ms Xint ω,
      ∫⁻ p in Ioo 0 (D.L ω ρ) ×ˢ (univ : Set ℝ),
        f (latticeShift z ω, ρ, rParam (D.lAt ρ) (D.bAt ρ) ω z p.1,
          (p.2 - Profile (D.bAt ρ) ω p.1 z) / mShift (D.bAt ρ) ω z p.1)) ∂P) =
    ∫⁻ ω, (∑' ρ : jumpSetIntPlus P μ J O Ms Xint ω,
      ∫⁻ p in Ioo 0 (D.L ω ρ) ×ˢ (univ : Set ℝ), f (ω, ρ, p.1, p.2)) ∂P

/-- Statement of `marked_mem_div_iff_forall_root` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F727 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ u ∈ varNodes C J O ω ρ,
      (u ∈ D.divPlus C J O ω ρ ↔
        ∀ x : Vertex, divergesAlong (O.Gp ρ ω x) (fun w => O.Bp ρ ω x w - D.b ω ρ u x w)) ∧
      (u ∈ D.divMinus C J O ω ρ ↔
        ∀ x : Vertex, divergesAlong (O.Gm ρ ω x) (fun w => O.Bm ρ ω x w - D.b ω ρ u x w))

/-- Statement of `marked_mem_div_iff_canonExcess_eq_top` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F728 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ g (hg : g ∈ varFamily C J O ω ρ), ∀ t : ℝ, 0 ≤ t →
      varValue C J O ω ρ g = ENNReal.ofReal t →
        (t ∈ D.divPlus C J O ω ρ ↔ canonExcessPlus O ω (g 0) ρ g hg.1 = ⊤) ∧
        (t ∈ D.divMinus C J O ω ρ ↔ canonExcessMinus O ω (g 0) ρ g hg.1 = ⊤)

/-- Statement of `marked_endpoints_mem_div` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F729 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      (0 ∈ D.divMinus C J O ω ρ ∧ 0 ∉ D.divPlus C J O ω ρ) ∧
      (D.L ω ρ ∈ D.divPlus C J O ω ρ ∧ D.L ω ρ ∉ D.divMinus C J O ω ρ)

/-- Statement of `divPlus_upSet` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F730 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      ∀ u₁ ∈ varNodes C J O ω ρ, ∀ u₂ ∈ varNodes C J O ω ρ, u₁ < u₂ →
        u₁ ∈ D.divPlus C J O ω ρ → u₂ ∈ D.divPlus C J O ω ρ

/-- Statement of `divMinus_downSet` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F731 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      ∀ u₁ ∈ varNodes C J O ω ρ, ∀ u₂ ∈ varNodes C J O ω ρ, u₁ < u₂ →
        u₂ ∈ D.divMinus C J O ω ρ → u₁ ∈ D.divMinus C J O ω ρ

/-- Statement of `exists_mem_divPlus_inter_divMinus_of_not_mem_divPlus` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F732 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ)
    (Ms : ℝ) (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ g ∈ varFamily C J O ω ρ, ∀ t : ℝ,
      0 < t → t < D.L ω ρ → varValue C J O ω ρ g = ENNReal.ofReal t → t ∉ D.divPlus C J O ω ρ →
        (D.divPlus C J O ω ρ ∩ D.divMinus C J O ω ρ).Nonempty

/-- Statement of `exists_mem_divPlus_inter_divMinus_of_not_mem_divMinus` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F733 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ)
    (Ms : ℝ) (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ g ∈ varFamily C J O ω ρ, ∀ t : ℝ,
      0 < t → t < D.L ω ρ → varValue C J O ω ρ g = ENNReal.ofReal t → t ∉ D.divMinus C J O ω ρ →
        (D.divPlus C J O ω ρ ∩ D.divMinus C J O ω ρ).Nonempty

/-- Statement of `marked_dichotomy` (`Obligations/VarParamCovariance.lean`). -/
abbrev Stmt.F734 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀) {H₀ : ℝ}
    (Xint : Set (Config × Slope)) (_ : Xint ⊆ palmIntPlus μ C J t₀ H₀ O)
    (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xint D),
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ t ∈ Icc 0 (D.L ω ρ),
      ∀ (hl : (varNodes C J O ω ρ ∩ Icc 0 t).Nonempty)
        (hr : (varNodes C J O ω ρ ∩ Icc t (D.L ω ρ)).Nonempty),
        ({tMinus C J O ω ρ t hl, tPlus D C J O ω ρ t hr} : Set ℝ) ⊆ D.divPlus C J O ω ρ ∨
          ({tMinus C J O ω ρ t hl, tPlus D C J O ω ρ t hr} : Set ℝ) ⊆ D.divMinus C J O ω ρ

end AhlbergHoffman.A2.PartF
