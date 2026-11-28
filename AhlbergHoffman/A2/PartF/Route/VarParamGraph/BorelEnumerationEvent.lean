/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelEnumerationDomain
public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelEnumerationIntervals

/-! # Full Borel events for cylinder selection -/

@[expose] public section
open MeasureTheory Filter Set
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamGraphAux

/-- Restrict the Borel domain to metric configurations and genuine endpoint rays. -/
theorem exists_borel_domain_with_rays (hF735 : Stmt.F735) (hF222 : Stmt.F222)
    (hF219 : Stmt.F219)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (hXm : MeasurableSet Xint) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} ∧
      (∀ ω ∈ E, IsMetricConfig ω ∧ ∀ y, C.G J.rStar ω y ∈ rays ω y) ∧
      ∀ y : Vertex,
        (Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
          p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => C.G J.rStar p.1.1 y)) ∧
        (Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
          p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => O.Gp p.1.2 p.1.1 y)) ∧
        (Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
          p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => O.Gm p.1.2 p.1.1 y)) ∧
        ∀ ω ∈ E, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
          O.Gp ρ ω y ∈ rays ω y ∧ O.Gm ρ ω y ∈ rays ω y := by
  obtain ⟨E₀, hm₀, hf₀, hU₀⟩ := hF735 P hP hμ hQ hC hJ hO Ms Xint hXm
  obtain ⟨E₁, hm₁, hf₁, hOmeas⟩ := hF222 P hP hμ hQ hC hJ hO
  have hr := hQ.1 (NonCoalescenceAux.rStar_mem_net hQ hJ.1)
  have hcanon := hC J.rStar hr
  obtain ⟨E₂, hf₂, hm₂, hgood⟩ :=
    ((ae_isMetricConfig P hP).and (hcanon.1.1.2.1.and (hF219 P hP hμ hQ hC hJ hO))).exists_measurable_mem
  let E := E₀ ∩ E₁ ∩ E₂
  have hmE : MeasurableSet E := (hm₀.inter hm₁).inter hm₂
  have hfE : P Eᶜ = 0 := by
    apply mem_ae_iff.mp
    filter_upwards [mem_ae_iff.mpr hf₀, mem_ae_iff.mpr hf₁, hf₂]
      with ω h₀ h₁ h₂
    exact ⟨⟨h₀, h₁⟩, h₂⟩
  have hUE : MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} := by
    convert hU₀.inter ((hm₁.inter hm₂).preimage measurable_fst) using 1
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, E]
    tauto
  refine ⟨E, hmE, hfE, hUE, fun ω hω => ⟨(hgood ω hω.2).1, (hgood ω hω.2).2.1⟩, ?_⟩
  intro y
  let U := {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1}
  have hωm : Measurable (fun p : U => p.1.1) := measurable_fst.comp measurable_subtype_coe
  have hρm : Measurable (fun p : U => p.1.2) := measurable_snd.comp measurable_subtype_coe
  let f : U → ↥E₁ × ↥(slopeSet P ∩ J.int μ) := fun p =>
    (⟨p.1.1, p.2.1.1.2⟩, ⟨p.1.2, p.2.2.1.1, p.2.2.1.2.1⟩)
  have hfm : Measurable f :=
    hωm.subtype_mk.prodMk hρm.subtype_mk
  refine ⟨((measurable_pi_apply y).comp hcanon.1.1.1).comp hωm,
    (hOmeas y y).1.comp hfm, (hOmeas y y).2.1.comp hfm, ?_⟩
  intro ω hω ρ hρ
  have hc := (hgood ω hω.2).2.2 ρ ⟨hρ.1.1, hρ.1.2.1⟩
  exact ⟨(hc (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.2.1 y,
    (hc (O.Gm ρ ω, O.Bm ρ ω) (by simp)).2.2.1 y⟩

end VarParamGraphAux
end AhlbergHoffman.A2.PartF
