/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedDrift
public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionMeasurable

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.RefDiverge
public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.AFinPackingContradictionLine

public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder

public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValuesOrder

/-!
# The reference ray eventually lies outside every pocket

Transport the cyclic end order and use the order criterion for marked lines.
-/
@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F845 (hF838 : Stmt.F838) (hF830 : Stmt.F830)
    (hF219 : Stmt.F219) : Stmt.F845 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  have he := MarkedDriftAux.ae_env_of_current hM (hF219 P hP hμ hQ hC hJ hO)
  have ht := MarkedDriftAux.ae_env_of_current hM
    (hF830 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG)
  intro ι
  filter_upwards [he, ht,
    hF838 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι]
      with ξ he ht hord
  intro hξ hl hu m Λ hΛ
  have hgood : ξ ∈ markedGood P μ C J O Ms Xb D G := by
    cases ι <;> exact hξ.1
  have hρ := hgood.1.1.2.1
  obtain ⟨_, _, hleft, hright, -, hmid, -⟩ := hgood.2
  have ho := hord hξ hl hu
  let c := refRay O ι ξ.ρ ξ.ω (markedXMinus D ξ 0)
  have hc : c ∈ rays ξ.ω (markedXMinus D ξ 0) := by
    cases ι
    · exact (he ξ.ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gm ξ.ρ ξ.ω, O.Bm ξ.ρ ξ.ω) (by simp)).2.2.1 _
    · exact (he ξ.ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gp ξ.ρ ξ.ω, O.Bp ξ.ρ ξ.ω) (by simp)).2.2.1 _
  have hcr : Coalesce (refRay O ι ξ.ρ ξ.ω 0) c := by
    cases ι
    · exact hρ.2.2.2.2 0 _
    · exact hρ.2.2.2.1 0 _
  have hnr : ¬ Coalesce c (markedRightRay C J O D G ξ m hl) := fun hh =>
    ho.1 (PartA.coalesce_trans (hright 0 m)
      (PartA.coalesce_trans (PartA.coalesce_symmetric hh) (PartA.coalesce_symmetric hcr)))
  have hnl : ¬ Coalesce c (markedLeftRay C J O D G ξ m hu) := fun hh =>
    ho.2.1 (PartA.coalesce_trans (hleft 0 m)
      (PartA.coalesce_trans (PartA.coalesce_symmetric hh) (PartA.coalesce_symmetric hcr)))
  have hccw0 : EndsCCW (markedRightRay C J O D G ξ 0 hl)
      (markedLeftRay C J O D G ξ 0 hu) (refRay O ι ξ.ρ ξ.ω 0) := by
    cases ι
    · exact VarParamAux.endsCCW_of_strict_cut_chain hmid (ho.2.2.2 rfl)
    · exact (VarParamAux.endsCCW_of_strict_cut_chain (ho.2.2.1 rfl) hmid).rotate
  have hccw := PartD.flowOrd_third hcr
    (PartD.flowOrd_second (hleft 0 m) (PartD.flowOrd_first (hright 0 m) hccw0))
  have hcrit := ht ξ rfl hgood.1.1 hl hu m Λ hΛ c (by simpa only [hc.1] using hc) hnr hnl
  refine ⟨?_, hcrit.2.mpr hccw⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp hcrit.1
  apply ((Finset.range K).finite_toSet.image c).subset
  rintro z ⟨⟨k, rfl⟩, hz⟩
  refine ⟨k, ?_, rfl⟩
  by_contra! hk
  exact hK k (by simpa only [Finset.mem_coe, Finset.mem_range, not_lt] using hk) hz

end AhlbergHoffman.A2.PartF
