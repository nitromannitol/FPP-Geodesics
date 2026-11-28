/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.CovarianceBAIntegral
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovExtend

/-!
# Covariance of the good parameter times

The inverse reparametrization and the chain
rule transport every edge derivative and every shifted speed. Applying the
same argument with the opposite translation gives equality of the sets.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

theorem ae_mem_marked_goodTimes {D : MarkedVarData} {ω : Config} {ρ : Slope}
    (h : volume (Ioo 0 (D.L ω ρ) \ D.goodTimes ω ρ) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 (D.L ω ρ)), t ∈ D.goodTimes ω ρ := by
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
  have he : {t | ¬t ∈ D.goodTimes ω ρ} ∩ Ioo 0 (D.L ω ρ) =
      Ioo 0 (D.L ω ρ) \ D.goodTimes ω ρ := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff]
    tauto
  rw [he]
  exact h

theorem rParam_zero_shift {D : MarkedVarData} {ω : Config} {ρ : Slope}
    (h : volume (Ioo 0 (D.L ω ρ) \ D.goodTimes ω ρ) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 (D.L ω ρ)) :
    rParam (D.lAt ρ) (D.bAt ρ) ω 0 t = t := by
  have hg := Marked.ae_Ioc_of_ae_Ioo (ae_mem_marked_goodTimes h)
  have he : mShift (D.bAt ρ) ω 0 =ᵐ[volume.restrict (Ioc 0 t)] fun _ => 1 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2) hg] with v hv
    simpa only [mShift, shiftEdge, sub_zero] using hv.2.2.1
  unfold rParam
  rw [intervalIntegral.integral_of_le ht.1, integral_congr_ae he]
  simp [ht.1]

theorem param_mem_Ioo {L L' : ℝ} {r : ℝ → ℝ} (hL : 0 ≤ L) (hr0 : r 0 = 0)
    (hbij : BijOn r (Icc 0 L) (Icc 0 L')) (hm : StrictMonoOn r (Icc 0 L))
    {t : ℝ} (ht : t ∈ Ioo 0 L) : r t ∈ Ioo 0 L' := by
  have hend := param_endpoint hL hbij hm
  constructor
  · rw [← hr0]
    exact hm ⟨le_rfl, hL⟩ (Ioo_subset_Icc_self ht) ht.1
  · rw [← hend]
    exact hm (Ioo_subset_Icc_self ht) ⟨hL, le_rfl⟩ ht.2

theorem param_continuous {D : MarkedVarData} {ω : Config} {ρ : Slope} {z : Vertex}
    (hL : 0 ≤ D.L ω ρ)
    (hbd : ∀ᵐ t ∂volume.restrict (Ioo 0 (D.L ω ρ)),
      (Marked.shiftConst z)⁻¹ ≤ mShift (D.bAt ρ) ω z t ∧
        mShift (D.bAt ρ) ω z t ≤ Marked.shiftConst z) :
    ContinuousOn (rParam (D.lAt ρ) (D.bAt ρ) ω z) (Icc 0 (D.L ω ρ)) := by
  have hi : IntervalIntegrable (mShift (D.bAt ρ) ω z) volume 0 (D.L ω ρ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
    exact Marked.integrableOn_of_bounds (measurable_speed _ _ _) hbd
  have hh := intervalIntegral.continuousOn_primitive_interval' hi
    (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 (D.L ω ρ))
  rwa [uIcc_of_le hL] at hh

theorem goodTimes_image_subset {D : MarkedVarData} {ω : Config} {ρ : Slope} {z : Vertex}
    (hinv1 : ∀ t ∈ Ioo 0 (D.L ω ρ),
      rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z)
        (rParam (D.lAt ρ) (D.bAt ρ) ω z t) = t)
    (hinv2 : ∀ u ∈ Ioo 0 (D.L (latticeShift z ω) ρ),
      rParam (D.lAt ρ) (D.bAt ρ) ω z
        (rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z) u) = u)
    (hinv3 : ∀ u ∈ Ioo 0 (D.L (latticeShift z ω) ρ),
      rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z) u ∈ Ioo 0 (D.L ω ρ))
    (hinv4 : ∀ t ∈ Ioo 0 (D.L ω ρ),
      rParam (D.lAt ρ) (D.bAt ρ) ω z t ∈ Ioo 0 (D.L (latticeShift z ω) ρ))
    (hcont : ContinuousOn (rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z))
      (Icc 0 (D.L (latticeShift z ω) ρ)))
    (hcov : ∀ t ∈ Icc 0 (D.L ω ρ), ∀ x y,
      D.b (latticeShift z ω) ρ (rParam (D.lAt ρ) (D.bAt ρ) ω z t) x y =
        D.b ω ρ t (x + z) (y + z))
    (hcomp : ∀ w t, t ∈ Icc 0 (D.L ω ρ) →
      rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) w
        (rParam (D.lAt ρ) (D.bAt ρ) ω z t) = rParam (D.lAt ρ) (D.bAt ρ) ω (z + w) t) :
    rParam (D.lAt ρ) (D.bAt ρ) ω z '' D.goodTimes ω ρ ⊆
      D.goodTimes (latticeShift z ω) ρ := by
  rintro _ ⟨t, ht, rfl⟩
  have hmpos : 0 < mShift (D.bAt ρ) ω z t := lt_of_lt_of_le (inv_pos.mpr (Marked.shiftConst_pos z))
    (speed_bounds_of_sum_one (D.bAt ρ) ω z t ht.2.2.1).1
  obtain ⟨htI, hdiff, -, hderiv⟩ := ht
  have huI := hinv4 t htI
  have hgu : rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z) (rParam (D.lAt ρ) (D.bAt ρ) ω z t) = t := hinv1 t htI
  have hnhds : Ioo 0 ((D.lAt ρ) (latticeShift z ω)) ∈ 𝓝 (rParam (D.lAt ρ) (D.bAt ρ) ω z t) :=
    isOpen_Ioo.mem_nhds huI
  -- the inverse `g = r_{-z}^{θ_z ω}` is continuous at `u = r_z(t)` and has derivative `1 / m_z(t)`
  have hgc : ContinuousAt (rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z)) (rParam (D.lAt ρ) (D.bAt ρ) ω z t) :=
    (hcont.mono Ioo_subset_Icc_self).continuousAt hnhds
  have hgd : HasDerivAt (rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z)) (mShift (D.bAt ρ) ω z t)⁻¹
      (rParam (D.lAt ρ) (D.bAt ρ) ω z t) := by
    refine HasDerivAt.of_local_left_inverse hgc ?_ hmpos.ne'
      (Filter.mem_of_superset hnhds fun y hy => hinv2 y hy)
    rw [hgu]
    exact hderiv z
  -- near `u`, the coordinates of `θ_z ω` are those of `ω` read through `g`
  have hloc : ∀ e' : EdgeIndex,
      (fun r => edgeValue ((D.bAt ρ) (latticeShift z ω) r) e') =ᶠ[𝓝 (rParam (D.lAt ρ) (D.bAt ρ) ω z t)]
        (fun r => edgeValue ((D.bAt ρ) ω r) (edgeAdd z e')) ∘
          rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z) := by
    intro e'
    filter_upwards [hnhds] with y hy
    have hgy : rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z) y ∈ Icc 0 ((D.lAt ρ) ω) :=
      Ioo_subset_Icc_self (hinv3 y hy)
    have hc := hcov _ hgy
    rw [hinv2 y hy] at hc
    have hcoc : (D.bAt ρ) (latticeShift z ω) y =
        shiftCocycle z ((D.bAt ρ) ω (rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z) y)) := by
      funext x x'
      exact hc x x'
    simp only [Function.comp_apply, hcoc, edgeValue_shiftCocycle]
  have hder : ∀ e' : EdgeIndex, HasDerivAt (fun r => edgeValue ((D.bAt ρ) (latticeShift z ω) r) e')
      (deriv (fun r => edgeValue ((D.bAt ρ) ω r) (edgeAdd z e')) t * (mShift (D.bAt ρ) ω z t)⁻¹)
      (rParam (D.lAt ρ) (D.bAt ρ) ω z t) := by
    intro e'
    have h1 : HasDerivAt (fun r => edgeValue ((D.bAt ρ) ω r) (edgeAdd z e'))
        (deriv (fun r => edgeValue ((D.bAt ρ) ω r) (edgeAdd z e')) t)
        (rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z) (rParam (D.lAt ρ) (D.bAt ρ) ω z t)) := by
      rw [hgu]
      exact (hdiff (edgeAdd z e')).hasDerivAt
    exact (h1.comp _ hgd).congr_of_eventuallyEq (hloc e')
  -- the shifted speeds of `θ_z ω` at `u`
  have hm' : ∀ w : Vertex, mShift (D.bAt ρ) (latticeShift z ω) w (rParam (D.lAt ρ) (D.bAt ρ) ω z t) =
      mShift (D.bAt ρ) ω (z + w) t * (mShift (D.bAt ρ) ω z t)⁻¹ := by
    intro w
    have hs : ∀ e' : EdgeIndex, shiftEdge (z + w) (edgeAdd z e') = shiftEdge w e' := by
      intro e'
      simp only [shiftEdge, edgeAdd, Prod.mk.injEq, and_true]
      abel
    have hre : ∑' e' : EdgeIndex, edgeCoeff (shiftEdge (z + w) (edgeAdd z e')) *
        |deriv (fun r => edgeValue ((D.bAt ρ) ω r) (edgeAdd z e')) t| = mShift (D.bAt ρ) ω (z + w) t :=
      tsum_edgeAdd z (fun e => edgeCoeff (shiftEdge (z + w) e) *
        |deriv (fun r => edgeValue ((D.bAt ρ) ω r) e) t|)
    have hterm : ∀ e' : EdgeIndex, edgeCoeff (shiftEdge w e') *
        |deriv (fun r => edgeValue ((D.bAt ρ) (latticeShift z ω) r) e') (rParam (D.lAt ρ) (D.bAt ρ) ω z t)| =
        edgeCoeff (shiftEdge (z + w) (edgeAdd z e')) *
          |deriv (fun r => edgeValue ((D.bAt ρ) ω r) (edgeAdd z e')) t| * (mShift (D.bAt ρ) ω z t)⁻¹ := by
      intro e'
      rw [(hder e').deriv, abs_mul, abs_inv, abs_of_pos hmpos, hs e']
      ring
    change ∑' e' : EdgeIndex, edgeCoeff (shiftEdge w e') *
        |deriv (fun r => edgeValue ((D.bAt ρ) (latticeShift z ω) r) e') (rParam (D.lAt ρ) (D.bAt ρ) ω z t)| = _
    rw [tsum_congr hterm, tsum_mul_right, hre]
  have hsum' : ∑' e' : EdgeIndex, edgeCoeff e' *
      |deriv (fun r => edgeValue ((D.bAt ρ) (latticeShift z ω) r) e') (rParam (D.lAt ρ) (D.bAt ρ) ω z t)| = 1 := by
    have h0 := hm' 0
    rw [add_zero, mul_inv_cancel₀ hmpos.ne'] at h0
    have hc : ∀ e : EdgeIndex, shiftEdge 0 e = e := fun e => by
      simp only [shiftEdge, sub_zero]
    simpa only [mShift, hc] using h0
  have hrw : ∀ w : Vertex, HasDerivAt (fun r => rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) w r)
      (mShift (D.bAt ρ) (latticeShift z ω) w (rParam (D.lAt ρ) (D.bAt ρ) ω z t)) (rParam (D.lAt ρ) (D.bAt ρ) ω z t) := by
    intro w
    have hloc' : (fun r => rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) w r) =ᶠ[𝓝 (rParam (D.lAt ρ) (D.bAt ρ) ω z t)]
        (fun r => rParam (D.lAt ρ) (D.bAt ρ) ω (z + w) r) ∘ rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z) := by
      filter_upwards [hnhds] with y hy
      have h := hcomp w _ (Ioo_subset_Icc_self (hinv3 y hy))
      rw [hinv2 y hy] at h
      exact h
    have h1 : HasDerivAt (fun r => rParam (D.lAt ρ) (D.bAt ρ) ω (z + w) r) (mShift (D.bAt ρ) ω (z + w) t)
        (rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z) (rParam (D.lAt ρ) (D.bAt ρ) ω z t)) := by
      rw [hgu]
      exact hderiv (z + w)
    rw [hm' w]
    exact (h1.comp _ hgd).congr_of_eventuallyEq hloc'
  exact ⟨huI, fun e' => (hder e').differentiableAt, hsum', hrw⟩

end VarParamCovarianceAux

theorem Route.F724 (hF714 : Stmt.F714) (hF719 : Stmt.F719) (hF720 : Stmt.F720)
    (hF723 : Stmt.F723) (hF502 : Stmt.F502) : Stmt.F724 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD z
  have h714 := hF714 P hP hμ hQ hC hJ hO Ms Xint D hD
  have h719 := hF719 P hP hμ hQ hC hJ hO Ms Xint D hD z
  have h719n := hF719 P hP hμ hQ hC hJ hO Ms Xint D hD (-z)
  have h720 := ae_all_iff.mpr (fun w => hF720 P hP hμ hQ hC hJ hO Ms Xint D hD z w)
  have h720n := ae_all_iff.mpr (fun w => hF720 P hP hμ hQ hC hJ hO Ms Xint D hD (-z) w)
  have h723 := hF723 P hP hμ hQ hC hJ hO Ms Xint D hD z
  have h723n := hF723 P hP hμ hQ hC hJ hO Ms Xint D hD (-z)
  filter_upwards [h714, h719, h720, h723, hD.length,
    (hP.ergodic.1 z).quasiMeasurePreserving.ae h714,
    (hP.ergodic.1 z).quasiMeasurePreserving.ae h719n,
    (hP.ergodic.1 z).quasiMeasurePreserving.ae h720n,
    (hP.ergodic.1 z).quasiMeasurePreserving.ae h723n,
    (hP.ergodic.1 z).quasiMeasurePreserving.ae hD.length,
    hF502 P hP hμ hQ hC hJ hO]
    with ω hgood hb hcomp hcov hlen hgoodz hbz hcompz hcovz hlenz hc
  intro ρ hρ
  have hρz := VarParamCovarianceAux.jump_mem_shift_of_covariance
    (fun r hr x => (hc z r hr 0 x).1)
    (fun r hr x => (hc z r hr 0 x).2.1)
    (fun r hr x y => (hc z r hr x y).2.2.2.2.1)
    (fun r hr x y => (hc z r hr x y).2.2.2.2.2.1) hρ
  have hback : latticeShift (-z) (latticeShift z ω) = ω := by
    rw [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero]
  have hbρ := hb ρ hρ
  have hbρz := hbz ρ hρz
  rw [← VarParamCovarianceAux.shiftConst_eq_pow] at hbρ
  rw [← VarParamCovarianceAux.shiftConst_eq_pow] at hbρz
  have hm := VarParamCovarianceAux.param_strictMono
    (inv_pos.mpr (Marked.shiftConst_pos z)) hbρ.2.2
  have hmz := VarParamCovarianceAux.param_strictMono
    (inv_pos.mpr (Marked.shiftConst_pos (-z))) hbρz.2.2
  have hi : ∀ t ∈ Ioo 0 (D.L ω ρ),
      rParam (D.lAt ρ) (D.bAt ρ) ω z t ∈ Ioo 0 (D.L (latticeShift z ω) ρ) :=
    fun t ht => VarParamCovarianceAux.param_mem_Ioo (hlen ρ hρ).1 (rParam_zero _ _ _ _) hbρ.2.1 hm ht
  have hiz : ∀ u ∈ Ioo 0 (D.L (latticeShift z ω) ρ),
      rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z) u ∈ Ioo 0 (D.L ω ρ) := by
    intro u hu
    have hh := VarParamCovarianceAux.param_mem_Ioo (hlenz ρ hρz).1 (rParam_zero _ _ _ _) hbρz.2.1 hmz hu
    simpa only [hback] using hh
  have hinv : ∀ t ∈ Ioo 0 (D.L ω ρ),
      rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z)
        (rParam (D.lAt ρ) (D.bAt ρ) ω z t) = t := by
    intro t ht
    have hh := hcomp (-z) ρ hρ t (Ioo_subset_Icc_self ht)
    rw [add_neg_cancel, VarParamCovarianceAux.rParam_zero_shift (hgood ρ hρ).1
      (Ioo_subset_Icc_self ht)] at hh
    exact hh
  have hinvz : ∀ u ∈ Ioo 0 (D.L (latticeShift z ω) ρ),
      rParam (D.lAt ρ) (D.bAt ρ) ω z
        (rParam (D.lAt ρ) (D.bAt ρ) (latticeShift z ω) (-z) u) = u := by
    intro u hu
    have hh := hcompz z ρ hρz u (Ioo_subset_Icc_self hu)
    rw [hback, neg_add_cancel, VarParamCovarianceAux.rParam_zero_shift (hgoodz ρ hρz).1
      (Ioo_subset_Icc_self hu)] at hh
    exact hh
  simp only [hback] at hcovz hcompz
  have hct := VarParamCovarianceAux.param_continuous (hlen ρ hρ).1 hbρ.1
  have hctz := VarParamCovarianceAux.param_continuous (hlenz ρ hρz).1 hbρz.1
  have hsub := VarParamCovarianceAux.goodTimes_image_subset hinv hinvz hiz hi hctz
    (hcov ρ hρ) (fun w t ht => hcomp w ρ hρ t ht)
  refine Subset.antisymm hsub ?_
  intro u hu
  have hsubz := VarParamCovarianceAux.goodTimes_image_subset
    (D := D) (ω := latticeShift z ω) (ρ := ρ) (z := -z)
  simp only [hback, neg_neg] at hsubz
  have hv := hsubz hinvz hinv hi hiz hct (hcovz ρ hρz)
    (fun w t ht => hcompz w ρ hρz t ht) ⟨u, hu, rfl⟩
  exact ⟨_, hv, hinvz u hu.1⟩

end AhlbergHoffman.A2.PartF
