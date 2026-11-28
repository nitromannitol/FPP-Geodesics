/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionFibre
public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Inverse

/-!
# Inverses of the translated marked crossings

The parameter composition law and good-time derivatives
give the inverse Jacobians. The slice inverse calculation then applies.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour
namespace MarkedCrossingAux

/-- A bijection of a set that is idempotent on that set fixes every point. -/
theorem bijOn_idempotent_eq_self {α : Type*} {S : Set α} {f : α → α}
    (hf : BijOn f S S) (hid : ∀ t ∈ S, f (f t) = f t) {t : α} (ht : t ∈ S) : f t = t :=
  hf.injOn (hf.mapsTo ht) ht (hid t ht)

/-- Differentiate the inverse parameter identity at a good time. -/
theorem marked_roundAt_of_comp {D : MarkedVarData} {ω : Config} {ρ : Slope} {z : Vertex} {t : ℝ}
    (ht : t ∈ D.goodTimes ω ρ)
    (ht' : rParam (D.lAt ρ) (D.bAt ρ) ω z t ∈ D.goodTimes (latticeShift z ω) ρ)
    (hcomp : ∀ u ∈ Icc 0 (D.L ω ρ),
      rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z)
        (rParam (D.lAt ρ) (D.bAt ρ) ω z u) = u)
    (hzero : rParam (D.lAt ρ) (D.bAt ρ) ω 0 t = t)
    (htrans0 : Cur.TransAt (D.lAt ρ) (D.bAt ρ) 0 ω t) :
    Cur.RoundAt (D.lAt ρ) (D.bAt ρ) z ω t := by
  have hder := (ht'.2.2.2 (-z)).comp t (ht.2.2.2 z)
  have heq : (fun u => rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z)
      (rParam (D.lAt ρ) (D.bAt ρ) ω z u)) =ᶠ[𝓝 t] (fun u => u) := by
    filter_upwards [Icc_mem_nhds ht.1.1 ht.1.2] with u hu
    exact hcomp u hu
  have hmul := (hder.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id t)
  refine ⟨hmul, hcomp t ⟨ht.1.1.le, ht.1.2.le⟩, ?_⟩
  have hz := htrans0.2.2.2 0
  simpa only [latticeShift_zero, hzero, zero_add, sub_self, zero_div] using hz

/-- A reference slice state is represented by its level coordinates. -/
theorem reference_stateOf {L : Config → ℝ} {B : Config → ℝ → Cocycle}
    (ξ : CrossingState L B) (hq : ξ.q = 0) :
    ∃ p : OutSet L B ξ.i, stateOf ξ.i p = ξ := by
  refine ⟨⟨(ξ.ω, ξ.t, ξ.s), ξ.time_window, (fun x h => ξ.regular ⟨x, h⟩), ?_⟩, ?_⟩
  · simpa only [hq] using ξ.outgoing
  · exact CrossingState.ext rfl rfl rfl hq.symm rfl

/-- The slice inverse formulas apply to any reference crossing with good level coordinates. -/
theorem inverse_reference_of_goodPt {L : Config → ℝ} {B : Config → ℝ → Cocycle}
    (ξ : CrossingState L B) (hq : ξ.q = 0)
    (hg : GoodPt L B (ξ.ω, ξ.t, ξ.s)) :
    translatedSuccessor L B (translatedPredecessor L B ξ) = ξ ∧
      translatedPredecessor L B (translatedSuccessor L B ξ) = ξ := by
  obtain ⟨p, hp⟩ := reference_stateOf ξ hq
  have hb : p.val = (ξ.ω, ξ.t, ξ.s) :=
    congrArg (fun ζ : CrossingState L B => (ζ.ω, ζ.t, ζ.s)) hp
  have hg' : GoodPt L B p.val := hb.symm ▸ hg
  rw [← hp]
  exact ⟨successor_predecessor_stateOf hg', predecessor_successor_stateOf hg'⟩

end MarkedCrossingAux
open MarkedCrossingAux

theorem Route.F804 (hF801 : Stmt.F801) (hF802 : Stmt.F802)
    (hF719 : Stmt.F719) (hF720 : Stmt.F720) (hF724 : Stmt.F724)
    (hF725 : Stmt.F725) : Stmt.F804 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD M hM
  obtain ⟨Ω, hmΩ, hprob, hinv, hsub⟩ := hXb.2.2.2.2
  have hΩ : ∀ᵐ ω ∂P, ω ∈ Ω := by
    apply mem_ae_iff.mpr
    change P Ωᶜ = 0
    rw [measure_compl hmΩ (measure_ne_top _ _), hprob]
    simp only [measure_univ, tsub_self]
  have ht := ae_all_iff.mpr (fun z : Vertex =>
    hF725 P hP hμ hQ hC hJ hO Ms Xb D hD z)
  have htshift := ae_all_iff.mpr (fun z : Vertex => (hP.ergodic.1 z).quasiMeasurePreserving.ae ht)
  have hg := ae_all_iff.mpr (fun z : Vertex =>
    hF724 P hP hμ hQ hC hJ hO Ms Xb D hD z)
  have hc' := ae_all_iff.mpr (fun z : Vertex => ae_all_iff.mpr (fun w : Vertex =>
    hF720 P hP hμ hQ hC hJ hO Ms Xb D hD z w))
  have hb := hF719 P hP hμ hQ hC hJ hO Ms Xb D hD 0
  have hall := ht.and (htshift.and (hg.and (hc'.and (hb.and hΩ))))
  have hbound := (hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hM).1
  have hac := (Measure.absolutelyContinuous_of_le hbound).trans (withDensity_absolutelyContinuous _ _)
  have hevent := ae_of_ae_map (measurable_marked_env D).aemeasurable (hac.ae_le hall)
  have hsig := (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hM).1
  filter_upwards [hevent, ae_restrict_mem₀ hsig] with ξ hξ hsigma
  obtain ⟨htrans, htransShift, hgood, hcomp, hbij, hωΩ⟩ := hξ
  have hρ := hsigma.2.1
  have htime := hsigma.2.2
  have hρshift (z : Vertex) : ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb (latticeShift z ξ.ω) := by
    have he := congrArg (fun S : Set Slope => ξ.ρ ∈ S) (hsub.2.1 z ξ.ω)
    exact ((show (latticeShift z ξ.ω ∈ Ω ∧ ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb (latticeShift z ξ.ω)) ↔
      (ξ.ω ∈ Ω ∧ ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ξ.ω) from Eq.to_iff he).mpr ⟨hωΩ, hρ⟩).2
  have hzero (u : ℝ) (hu : u ∈ Icc 0 (D.L ξ.ω ξ.ρ)) :
      rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω 0 u = u := by
    have hb0 := (hbij ξ.ρ hρ).2.1
    rw [latticeShift_zero] at hb0
    apply bijOn_idempotent_eq_self hb0 ?_ hu
    intro v hv
    simpa only [latticeShift_zero, zero_add] using hcomp 0 0 ξ.ρ hρ v hv
  have hgoodShift (z : Vertex) :
      rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z ξ.t ∈ D.goodTimes (latticeShift z ξ.ω) ξ.ρ := by
    rw [← hgood z ξ.ρ hρ]
    exact mem_image_of_mem _ htime
  have hgoodPt : GoodPt (D.lAt ξ.ρ) (D.bAt ξ.ρ) (ξ.ω, ξ.t, ξ.s) := by
    intro z
    refine ⟨htrans z ξ.ρ hρ ξ.t htime, ?_,
      htransShift z (-z) ξ.ρ (hρshift z) _ (hgoodShift z)⟩
    apply marked_roundAt_of_comp htime (hgoodShift z)
    · intro u hu
      have he := hcomp z (-z) ξ.ρ hρ u hu
      rw [add_neg_cancel] at he
      exact he.trans (hzero u hu)
    · exact hzero ξ.t ⟨ξ.time_window.1.le, ξ.time_window.2.le⟩
    · exact htrans 0 ξ.ρ hρ ξ.t htime
  have hmem : ∀ (ζ : CrossingState (D.lAt ξ.ρ) (D.bAt ξ.ρ))
      (hzω : ζ.ω = ξ.ω) (hzt : ζ.t = ξ.t),
      (⟨ξ.ρ, translatedPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ζ⟩ : MarkedState D) ∈
        markedSigma P μ J O Ms Xb D ∧
      (⟨ξ.ρ, translatedSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ζ⟩ : MarkedState D) ∈
        markedSigma P μ J O Ms Xb D := by
    intro ζ hzω hzt
    have hpre : Cur.TransAt (D.lAt ξ.ρ) (D.bAt ξ.ρ)
        (crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ζ).q ζ.ω ζ.t := by
      rw [hzω, hzt]; exact (hgoodPt _).1
    have hsuc : Cur.TransAt (D.lAt ξ.ρ) (D.bAt ξ.ρ)
        (crossingSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ζ).q ζ.ω ζ.t := by
      rw [hzω, hzt]; exact (hgoodPt _).1
    constructor
    · rw [translatedPredecessor_of hpre]
      exact ⟨rfl, by simpa only [MarkedState.ω, translateState, hzω] using hρshift _,
        by simpa only [MarkedState.ω, MarkedState.t, translateState, hzω, hzt] using hgoodShift _⟩
    · rw [translatedSuccessor_of hsuc]
      exact ⟨rfl, by simpa only [MarkedState.ω, translateState, hzω] using hρshift _,
        by simpa only [MarkedState.ω, MarkedState.t, translateState, hzω, hzt] using hgoodShift _⟩
  have hinverses := inverse_reference_of_goodPt ξ.state hsigma.1 hgoodPt
  exact ⟨(hmem ξ.state rfl rfl).1, (hmem ξ.state rfl rfl).2,
    congrArg (MarkedState.mk ξ.ρ) hinverses.1, congrArg (MarkedState.mk ξ.ρ) hinverses.2⟩

end AhlbergHoffman.A2.PartF
