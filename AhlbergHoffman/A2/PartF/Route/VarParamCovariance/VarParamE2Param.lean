/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.VarParamE2Speed
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.Omega5

/-!
# The marked reparametrization is a bi-Lipschitz bijection

Integrate the coefficient bounds, and use the
shifted upper endpoint ray in the covariance of the marked variation value to identify the terminal parameter.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

theorem jump_mem_shift_of_covariance {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {Ms : ℝ} {S : Set (Config × Slope)} {ω : Config} {z : Vertex}
    (hGp : ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x,
      O.Gp ρ (latticeShift z ω) x = fun n => O.Gp ρ ω (x + z) n - z)
    (hGm : ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x,
      O.Gm ρ (latticeShift z ω) x = fun n => O.Gm ρ ω (x + z) n - z)
    (hBp : ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x y,
      O.Bp ρ (latticeShift z ω) x y = O.Bp ρ ω (x + z) (y + z))
    (hBm : ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x y,
      O.Bm ρ (latticeShift z ω) x y = O.Bm ρ ω (x + z) (y + z))
    {ρ : Slope} (h : ρ ∈ jumpSetIntPlus P μ J O Ms S ω) :
    ρ ∈ jumpSetIntPlus P μ J O Ms S (latticeShift z ω) := by
  have hρ : ρ ∈ slopeSet P ∩ J.int μ := ⟨h.1.1, h.1.2.1⟩
  have hne (w : Vertex) (hw : O.Gp ρ ω w ≠ O.Gm ρ ω w) :
      O.Gp ρ (latticeShift z ω) (w - z) ≠ O.Gm ρ (latticeShift z ω) (w - z) := by
    rw [hGp ρ hρ, hGm ρ hρ, sub_add_cancel]
    intro he
    apply hw
    funext n
    have ht := congrArg (fun v : Vertex => v + z) (congrFun he n)
    simpa only [sub_add_cancel] using ht
  have hanchor : ∀ x, IsAnchoredTwoSided P μ J O Ms (latticeShift z ω) x ρ := by
    intro x
    obtain ⟨_, _, w, hw, hgap⟩ := (h.2.2.1 (x + z)).left
    obtain ⟨_, _, v, hv, hgap'⟩ := (h.2.2.1 (x + z)).right
    constructor
    · refine ⟨hρ.1, hρ.2, w - z, hne w hw, ?_⟩
      simpa only [hBp ρ hρ, hBm ρ hρ, sub_add_cancel] using hgap
    · refine ⟨hρ.1, hρ.2, v - z, hne v hv, ?_⟩
      simpa only [hBp ρ hρ, hBm ρ hρ, sub_add_cancel] using hgap'
  have hjump : ρ ∈ jumpSet P μ J O (latticeShift z ω) := by
    refine ⟨hρ.1, hρ.2, ?_⟩
    intro he
    apply h.1.2.2
    funext x y
    have hh := congrFun (congrFun he (x - z)) (y - z)
    simpa only [hBp ρ hρ, hBm ρ hρ, sub_add_cancel] using hh
  refine ⟨hjump, ?_, hanchor, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := h.2.1
    refine ⟨v - z, ?_⟩
    rw [latticeShift_latticeShift, add_comm z (v - z), sub_add_cancel]
    exact hv
  · intro x y
    obtain ⟨i, j, ht⟩ := h.2.2.2.1 (x + z) (y + z)
    rw [hGp ρ hρ, hGp ρ hρ]
    exact ⟨i, j, fun k => congrArg (fun v : Vertex => v - z) (ht k)⟩
  · intro x y
    obtain ⟨i, j, ht⟩ := h.2.2.2.2 (x + z) (y + z)
    rw [hGm ρ hρ, hGm ρ hρ]
    exact ⟨i, j, fun k => congrArg (fun v : Vertex => v - z) (ht k)⟩

end VarParamCovarianceAux

theorem Route.F719 (hF714 : Stmt.F714) (hF721 : Stmt.F721) (hF502 : Stmt.F502)
    (hF704 : Stmt.F704) (hF701 : Stmt.F701) : Stmt.F719 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD z
  have hshift704 := (hP.ergodic.1 z).quasiMeasurePreserving.ae
    (hF704 P hP hμ hQ hC hJ hO Ms Xint)
  have hshiftL := (hP.ergodic.1 z).quasiMeasurePreserving.ae hD.length
  filter_upwards [hF714 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hF721 P hP hμ hQ hC hJ hO Ms Xint D hD z,
    hF502 P hP hμ hQ hC hJ hO, hF704 P hP hμ hQ hC hJ hO Ms Xint,
    hF701 P hP hμ hQ hC hJ hO Ms Xint, hD.length, hshift704, hshiftL]
    with ω h714 h721 hcov h704 h701 hL h704z hLz
  intro ρ hρ
  have hρJ : ρ ∈ slopeSet P ∩ J.int μ := ⟨hρ.1.1, hρ.1.2.1⟩
  have hρz := VarParamCovarianceAux.jump_mem_shift_of_covariance
    (fun r hr x => (hcov z r hr 0 x).1)
    (fun r hr x => (hcov z r hr 0 x).2.1)
    (fun r hr x y => (hcov z r hr x y).2.2.2.2.1)
    (fun r hr x y => (hcov z r hr x y).2.2.2.2.2.1) hρ
  have hlen := hL ρ hρ
  have hlenz := hLz ρ hρz
  have hgood : ∀ᵐ t ∂volume.restrict (Ioo 0 (D.L ω ρ)), t ∈ D.goodTimes ω ρ := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
    have heq : {t | ¬t ∈ D.goodTimes ω ρ} ∩ Ioo 0 (D.L ω ρ) =
        Ioo 0 (D.L ω ρ) \ D.goodTimes ω ρ := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff]
      tauto
    rw [heq]
    exact (h714 ρ hρ).1
  have hbd : ∀ᵐ t ∂volume.restrict (Ioo 0 (D.L ω ρ)),
      (Marked.shiftConst z)⁻¹ ≤ mShift (D.bAt ρ) ω z t ∧
        mShift (D.bAt ρ) ω z t ≤ Marked.shiftConst z := by
    filter_upwards [hgood] with t ht
    exact VarParamCovarianceAux.speed_bounds_of_sum_one _ ω z t ht.2.2.1
  have hmeas := VarParamCovarianceAux.measurable_speed (D.bAt ρ) ω z
  have hbounds : ∀ s ∈ Icc 0 (D.L ω ρ), ∀ t ∈ Icc 0 (D.L ω ρ), s ≤ t →
      (Marked.shiftConst z)⁻¹ * (t - s) ≤ rParam (D.lAt ρ) (D.bAt ρ) ω z t - rParam (D.lAt ρ) (D.bAt ρ) ω z s ∧
      rParam (D.lAt ρ) (D.bAt ρ) ω z t - rParam (D.lAt ρ) (D.bAt ρ) ω z s ≤ Marked.shiftConst z * (t - s) := by
    intro s hs t ht hst
    exact VarParamCovarianceAux.primitive_bounds hmeas hbd hs.1 hst ht.2
  have hmono : StrictMonoOn (rParam (D.lAt ρ) (D.bAt ρ) ω z) (Icc 0 (D.L ω ρ)) := by
    intro s hs t ht hst
    have hb := (hbounds s hs t ht hst.le).1
    have hpos := mul_pos (inv_pos.mpr (Marked.shiftConst_pos z)) (sub_pos.mpr hst)
    linarith only [hb, hpos]
  have hrnonneg : 0 ≤ rParam (D.lAt ρ) (D.bAt ρ) ω z (D.L ω ρ) := by
    have hb := (hbounds 0 ⟨le_rfl, hlen.1⟩ (D.L ω ρ) ⟨hlen.1, le_rfl⟩ hlen.1).1
    rw [rParam_zero, sub_zero, sub_zero] at hb
    exact (mul_nonneg (inv_pos.mpr (Marked.shiftConst_pos z)).le hlen.1).trans hb
  have hg : O.Gm ρ ω z ∈ varFamily C J O ω ρ :=
    ⟨by rw [((h701 ρ hρ).2.2 z).2.1.1]; exact ((h701 ρ hρ).2.2 z).2.1,
      Or.inl ⟨z, Or.inr rfl⟩⟩
  have hval := (h704 ρ hρ z).2.trans hlen.2.symm
  have hvalz := h721 ρ hρ _ hg (D.L ω ρ) hlen.1 hval
  have hgshift : (fun n => O.Gm ρ ω z n - z) = O.Gm ρ (latticeShift z ω) 0 := by
    simpa only [zero_add] using (hcov z ρ hρJ 0 0).2.1.symm
  rw [hgshift, (h704z ρ hρz 0).2, ← hlenz.2] at hvalz
  have hend := congrArg ENNReal.toReal hvalz
  rw [ENNReal.toReal_ofReal hlenz.1, ENNReal.toReal_ofReal hrnonneg] at hend
  have hint : IntervalIntegrable (mShift (D.bAt ρ) ω z) volume 0 (D.L ω ρ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlen.1]
    exact Marked.integrableOn_of_bounds hmeas hbd
  have hcont : ContinuousOn (rParam (D.lAt ρ) (D.bAt ρ) ω z) (Icc 0 (D.L ω ρ)) := by
    have hh := intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 (D.L ω ρ))
    rwa [uIcc_of_le hlen.1] at hh
  have himage := hcont.image_Icc_of_monotoneOn hlen.1 hmono.monotoneOn
  rw [rParam_zero, ← hend] at himage
  refine ⟨?_, ⟨?_, hmono.injOn, ?_⟩, ?_⟩
  · simpa only [VarParamCovarianceAux.shiftConst_eq_pow] using hbd
  · intro t ht
    rw [← himage]
    exact mem_image_of_mem _ ht
  · intro t ht
    rw [← himage] at ht
    exact ht
  · simpa only [VarParamCovarianceAux.shiftConst_eq_pow] using hbounds

end AhlbergHoffman.A2.PartF
