/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.VarParamE1Translate
public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.VarParamE1Integral
public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance

/-!
# Covariance of the marked variation value

Translation bijects the chains defining each
edge variation. Their weighted sum is the shifted parameter, by the
edgewise variation identity and termwise integration.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamCovarianceAux

/-- The chain translation and edgewise variation identities identify the shifted parameter. -/
theorem varValue_shift_of_order {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} (D : MarkedVarData) (z : Vertex)
    (hfamily : ∀ g, g ∈ varFamily C J O (latticeShift z ω) ρ ↔
      (fun n => g n + z) ∈ varFamily C J O ω ρ)
    (horder : ∀ g h, g ∈ varFamily C J O (latticeShift z ω) ρ →
      h ∈ varFamily C J O (latticeShift z ω) ρ →
      (cutLE C J (latticeShift z ω) 0 g h ↔
        cutLE C J ω 0 (fun n => g n + z) (fun n => h n + z)))
    (hlower : ∀ g, g ∈ varFamily C J O (latticeShift z ω) ρ →
      (cutLE C J (latticeShift z ω) 0 (O.Gp ρ (latticeShift z ω) 0) g ↔
        cutLE C J ω 0 (O.Gp ρ ω 0) (fun n => g n + z)))
    (hat : ∀ g (hg : g ∈ varFamily C J O ω ρ) s, s ∈ Icc 0 (D.L ω ρ) →
      varValue C J O ω ρ g = ENNReal.ofReal s → D.b ω ρ s = rayCocycle ω g hg.1)
    {g : Ray} (hg : g ∈ varFamily C J O ω ρ) {t : ℝ} (ht : 0 ≤ t)
    (hval : varValue C J O ω ρ g = ENNReal.ofReal t) (hdom : t ∈ Icc 0 (D.L ω ρ))
    (hsum : ENNReal.ofReal t = ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff e) *
      eVariationOn (fun s => edgeValue (D.b ω ρ s) e) (Icc 0 t))
    (hderiv : ∀ e : EdgeIndex,
      eVariationOn (fun s => edgeValue (D.b ω ρ s) e) (Icc 0 t) =
        ENNReal.ofReal (∫ v in (0 : ℝ)..t, |deriv (fun s => edgeValue (D.b ω ρ s) e) v|)) :
    varValue C J O (latticeShift z ω) ρ (fun n => g n - z) =
      ENNReal.ofReal (rParam (D.lAt ρ) (D.bAt ρ) ω z t) := by
  let g' : Ray := fun n => g n - z
  have hgAdd : (fun n => g' n + z) = g := by funext n; exact sub_add_cancel _ _
  have hg' : g' ∈ varFamily C J O (latticeShift z ω) ρ :=
    (hfamily g').mpr (by rw [hgAdd]; exact hg)
  have htranslate (e : EdgeIndex) : edgeVariation C J O (latticeShift z ω) ρ g' e =
      edgeVariation C J O ω ρ g (edgeAdd z e) := by
    have hh := VarParamCovarianceAux.edgeVariation_eq_of_translate z hfamily
      horder hlower hg' e
    simpa only [hgAdd] using hh
  have hedge (e : EdgeIndex) := VarParamCovarianceAux.edgeVariation_eq_curveVariation
    hat hdom hval hsum e
  have hr := VarParamCovarianceAux.rParam_eq_weighted_curveVariation (B := D.bAt ρ) (ω := ω) (D.lAt ρ) ht hsum.symm
    hderiv z
  let E : EdgeIndex ≃ EdgeIndex :=
    { toFun := edgeAdd z, invFun := shiftEdge z,
      left_inv := shiftEdge_edgeAdd z, right_inv := edgeAdd_shiftEdge z }
  change varValue C J O (latticeShift z ω) ρ g' = _
  calc
    _ = ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff e) * edgeVariation C J O ω ρ g (edgeAdd z e) := by
      unfold varValue
      exact tsum_congr fun e => congrArg (fun a => ENNReal.ofReal (edgeCoeff e) * a) (htranslate e)
    _ = ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff (shiftEdge z e)) * edgeVariation C J O ω ρ g e := by
      simpa only [E, Equiv.coe_fn_mk, shiftEdge_edgeAdd] using E.tsum_eq
        (fun e => ENNReal.ofReal (edgeCoeff (shiftEdge z e)) * edgeVariation C J O ω ρ g e)
    _ = ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff (shiftEdge z e)) *
        eVariationOn (fun s => edgeValue (D.b ω ρ s) e) (Icc 0 t) :=
      tsum_congr fun e => congrArg (fun a => ENNReal.ofReal (edgeCoeff (shiftEdge z e)) * a) (hedge e)
    _ = _ := hr.symm

end VarParamCovarianceAux

/-- Translating a family ray transforms its variation parameter by `rParam`. -/
theorem Route.F721 (hF703 : Stmt.F703) (hF713 : Stmt.F713) (hF714 : Stmt.F714)
    (hF502 : Stmt.F502) (hF707 : Stmt.F707) (hF701 : Stmt.F701)
    (hF208 : Stmt.F208) : Stmt.F721 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD z
  have heQ := (hF208 P hP hμ hQ hJ.isChartArc).1
  have heC := hC J.rStar (hQ.1 heQ)
  have hErShift := (hP.ergodic.1 z).quasiMeasurePreserving.ae heC.1.1.2.1
  have hmetShift := (hP.ergodic.1 z).quasiMeasurePreserving.ae (ae_isMetricConfig P hP)
  filter_upwards [(hF703 P hP hμ hQ hC hJ hO Ms Xint).2 z,
    hF713 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hF714 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hF502 P hP hμ hQ hC hJ hO, hF707 P hP hμ hQ hC hJ hO Ms Xint,
    hF701 P hP hμ hQ hC hJ hO Ms Xint,
    heC.1.1.2.2.1, heC.1.1.2.2.2, hErShift, hmetShift, hD.at_family, hD.length]
    with ω hfamily h713 h714 h502 h707 h701 hEcov hEcoal hEr hmetric hat hlen
  intro ρ hρ g hg t ht hval
  have hρJ : ρ ∈ slopeSet P ∩ J.int μ := ⟨hρ.1.1, hρ.1.2.1⟩
  have hEcova : (fun n => C.G J.rStar (latticeShift z ω) 0 n + z) = C.G J.rStar ω (0 + z) := by
    simp only [hEcov 0 z, sub_add_cancel]
  have horder (a b : Ray) (ha : a ∈ rays (latticeShift z ω) (a 0))
      (hb : b ∈ rays (latticeShift z ω) (b 0)) :
      cutLE C J (latticeShift z ω) 0 a b ↔
        cutLE C J ω 0 (fun n => a n + z) (fun n => b n + z) := by
    exact (VarParamAux.cutLE_translate_iff hmetric (hEr 0) hEcova ha hb).trans
      (PartD.endsLE_congr (hEcoal (0 + z) 0) ⟨0, 0, fun _ => rfl⟩ ⟨0, 0, fun _ => rfl⟩)
  have hpCov := (h502 z ρ hρJ 0 0).1
  have hpAdd : (fun n => O.Gp ρ (latticeShift z ω) 0 n + z) = O.Gp ρ ω z := by
    simp only [hpCov, zero_add, sub_add_cancel]
  have hpShift : O.Gp ρ (latticeShift z ω) 0 ∈ rays (latticeShift z ω) 0 := by
    apply PartA.theoremC_mem_rays_latticeShift_iff.mpr
    simpa only [hpAdd, zero_add] using ((h701 ρ hρ).2.2 z).1
  have hlower (a : Ray) (ha : a ∈ varFamily C J O (latticeShift z ω) ρ) :
      cutLE C J (latticeShift z ω) 0 (O.Gp ρ (latticeShift z ω) 0) a ↔
        cutLE C J ω 0 (O.Gp ρ ω 0) (fun n => a n + z) := by
    have hh := horder (O.Gp ρ (latticeShift z ω) 0) a (by rw [hpShift.1]; exact hpShift) ha.1
    have hc : Coalesce (fun n => O.Gp ρ (latticeShift z ω) 0 n + z) (O.Gp ρ ω 0) := by
      rw [hpAdd]; exact (h701 ρ hρ).1 z 0
    exact hh.trans (PartD.endsLE_congr ⟨0, 0, fun _ => rfl⟩ hc ⟨0, 0, fun _ => rfl⟩)
  have hL : D.L ω ρ = (varLength C J O ω ρ).toReal := by
    rw [← (hlen ρ hρ).2, ENNReal.toReal_ofReal (hlen ρ hρ).1]
  have hnodes : t ∈ varNodes C J O ω ρ := subset_closure ⟨ht, g, hg, hval⟩
  have hdom : t ∈ Icc 0 (D.L ω ρ) := hL ▸ (h707 ρ hρ).2.1 hnodes
  have hsum : ENNReal.ofReal t = ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff e) *
      eVariationOn (fun s => edgeValue (D.b ω ρ s) e) (Icc 0 t) := by
    simpa only [sub_zero] using h713 ρ hρ 0 t le_rfl ht hdom.2
  exact VarParamCovarianceAux.varValue_shift_of_order D z (hfamily ρ hρ)
    (fun a b ha hb => horder a b ha.1 hb.1) hlower (hat ρ hρ) hg ht hval hdom hsum
    (fun e => (h714 ρ hρ).2 e 0 t le_rfl ht hdom.2)

end AhlbergHoffman.A2.PartF
