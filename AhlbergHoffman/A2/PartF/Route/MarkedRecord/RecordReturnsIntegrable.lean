/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.RecordReturnsEstimate
/-!
# Integrability of the marked record defect

Box weights dominate the endpoint and excursion
costs. The environment bound, weighted Kac inequality and invariance give
the displayed constants 96 and 48.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F864 (hF863 : Stmt.F863) (hF802 : Stmt.F802) (hF862 : Stmt.F862)
    (hF856 : Stmt.F856) (hF861 : Stmt.F861) (hF855 : Stmt.F855)
    (hF222 : Stmt.F222) (hF859 : Stmt.F859) : Stmt.F864 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι σ hσ R₀ hR₀
  have hest := MarkedRecordAux.recordDefect_finiteIntegral_estimate hF863 hF802 hF862 hF856 hF861 hF859
    P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hFm := MarkedRecordAux.recordDefect_aestronglyMeasurable hF863 hF856 hF855 hF222 hF859
    P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hUp := (hF861 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀
    Xb hXb hD hG hM ι σ hσ R₀ hR₀).2
  refine ⟨?_, hest.2⟩
  unfold markedRecordMeasure ProbabilityTheory.cond
  have hint : Integrable _ _ := ⟨hFm, hest.1⟩
  exact hint.smul_measure (ENNReal.inv_ne_top.2 hUp.ne')

end AhlbergHoffman.A2.PartF
