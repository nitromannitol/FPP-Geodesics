/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionMeasurable

/-!
# Measurability of the nearest marked parameters

The raw current has an absolutely continuous environment marginal. The Borel
parameter domains therefore give almost-everywhere measurable nearest
parameters on the current, including before restriction to the reference cell.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedDriftAux

theorem markedCurrent_env_ac {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData} {M : Measure (MarkedState D)}
    (hM : IsMarkedCurrent P μ J O Ms Xb D M) :
    Measure.map (fun ξ : MarkedState D => ξ.ω) M ≪ P := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hz
  rw [Measure.map_apply (MarkedCrossingAux.measurable_marked_env D) hE,
    hM _ ((MarkedCrossingAux.measurable_marked_env D) hE)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [show ∀ᵐ ω ∂P, ω ∉ E from ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hz)] with ω hω
  exact MarkedCrossingAux.markedKernel_env_zero P μ J O Ms Xb D ω hE hω

theorem markedCurrent_ae_env {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData} {M : Measure (MarkedState D)}
    (hM : IsMarkedCurrent P μ J O Ms Xb D M) {p : Config → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    ∀ᵐ ξ : MarkedState D ∂M, p ξ.ω :=
  ae_of_ae_map (MarkedCrossingAux.measurable_marked_env D).aemeasurable
    ((markedCurrent_env_ac hM).ae_le hp)

theorem current_ae_parameter_domain {P : Measure Config} {μ : PlaneNorm} {C : Canon} {J : Chart}
    {O : OneSided} {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData}
    {M : Measure (MarkedState D)} (hD : IsMarkedVarParam P μ C J O Ms Xb D)
    (hM : IsMarkedCurrent P μ J O Ms Xb D M) {E : Set Config} (hz : P Eᶜ = 0)
    (hV : MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧
      q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal}) :
    ∀ᵐ ξ : MarkedState D ∂M, ξ.ω ∈ E ∧ ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ξ.ω ∧
      ξ.t ∈ Icc 0 (varLength C J O ξ.ω ξ.ρ).toReal := by
  have hc := MarkedCrossingAux.measurable_marked_coord D
  have hb : Measurable (fun ξ : MarkedState D => (ξ.ω, ξ.ρ, ξ.t)) :=
    hc.fst.prodMk (hc.snd.fst.prodMk hc.snd.snd.fst)
  apply MarkedCrossingAux.ae_mem_of_markedCurrent hM (hV.preimage hb)
  filter_upwards [mem_ae_iff.mpr hz, hD.length] with ω hω hlen
  intro ξ heq hρ
  subst ω
  have hL : (varLength C J O ξ.ω ξ.ρ).toReal = D.L ξ.ω ξ.ρ := by
    rw [← (hlen ξ.ρ hρ).2, ENNReal.toReal_ofReal (hlen ξ.ρ hρ).1]
  refine ⟨hω, hρ, ?_⟩
  rw [hL]
  exact Ioo_subset_Icc_self ξ.time_window

theorem aemeasurable_marked_nearest_of_domain {P : Measure Config} {μ : PlaneNorm} {C : Canon}
    {J : Chart} {O : OneSided} {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData}
    {M : Measure (MarkedState D)} (hD : IsMarkedVarParam P μ C J O Ms Xb D)
    (hM : IsMarkedCurrent P μ J O Ms Xb D M) {E : Set Config} (hz : P Eᶜ = 0)
    (hV : MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧
      q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal})
    (hlow : Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧ q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal} =>
      sSup (varNodes C J O q.1.1 q.1.2.1 ∩ Icc 0 q.1.2.2)))
    (hupp : Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧ q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal} =>
      sInf (varNodes C J O q.1.1 q.1.2.1 ∩ Icc q.1.2.2 (varLength C J O q.1.1 q.1.2.1).toReal))) :
    AEMeasurable (fun ξ : MarkedState D => sSup (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t)) M ∧
    AEMeasurable (fun ξ : MarkedState D => sInf (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ))) M ∧
    (∀ᵐ ξ : MarkedState D ∂M, ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ξ.ω) := by
  let U : Set (MarkedState D) := {ξ | ξ.ω ∈ E ∧ ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ξ.ω ∧
    ξ.t ∈ Icc 0 (varLength C J O ξ.ω ξ.ρ).toReal}
  have hc := MarkedCrossingAux.measurable_marked_coord D
  have hb : Measurable (fun ξ : MarkedState D => (ξ.ω, ξ.ρ, ξ.t)) :=
    hc.fst.prodMk (hc.snd.fst.prodMk hc.snd.snd.fst)
  have hU : MeasurableSet U := hV.preimage hb
  have hfull : ∀ᵐ ξ ∂M, ξ ∈ U := current_ae_parameter_domain hD hM hz hV
  let f : U → {q : Config × Slope × ℝ // q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧
      q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal} :=
    fun ξ => ⟨(ξ.1.ω, ξ.1.ρ, ξ.1.t), ξ.2⟩
  have hf : Measurable f := (hb.comp (measurable_subtype_coe : Measurable (Subtype.val : U → MarkedState D))).subtype_mk
  have hupper : AEMeasurable (fun ξ : MarkedState D =>
      sInf (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (varLength C J O ξ.ω ξ.ρ).toReal)) M :=
    MarkedCrossingAux.aemeasurable_of_full_subtype hU hfull (hupp.comp hf :)
  refine ⟨MarkedCrossingAux.aemeasurable_of_full_subtype hU hfull (hlow.comp hf :), ?_,
    hfull.mono (fun _ h => h.2.1)⟩
  apply hupper.congr
  filter_upwards [hfull, markedCurrent_ae_env hM hD.length] with ξ hξ hlen
  rw [← (hlen ξ.ρ hξ.2.1).2, ENNReal.toReal_ofReal (hlen ξ.ρ hξ.2.1).1]

theorem aemeasurable_marked_nearest (hF738 : Stmt.F738)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xb : Set (Config × Slope)) (hXb : MeasurableSet Xb)
    {D : MarkedVarData} (hD : IsMarkedVarParam P μ C J O Ms Xb D)
    {M : Measure (MarkedState D)} (hM : IsMarkedCurrent P μ J O Ms Xb D M) :
    AEMeasurable (fun ξ : MarkedState D => sSup (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t)) M ∧
    AEMeasurable (fun ξ : MarkedState D => sInf (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ))) M ∧
    (∀ᵐ ξ : MarkedState D ∂M, ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ξ.ω) := by
  obtain ⟨E, _, hz, _, _, hV, hlow, hupp⟩ := hF738 P hP hμ hQ hC hJ hO Ms Xb hXb
  exact aemeasurable_marked_nearest_of_domain hD hM hz hV hlow hupp

end MarkedDriftAux
end AhlbergHoffman.A2.PartF
