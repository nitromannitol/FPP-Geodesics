/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.VarParamE2Param
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Fibre
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Measurable
public import AhlbergHoffman.A2.Shape.Basic

/-!
# Invariance of the marked lower integral

The fibre change of variables cancels the
speed against the affine level scaling. Translation then preserves the outer
lower integral, even when the sum over slopes is not measurable.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

theorem param_strictMono {L : ℝ} {r : ℝ → ℝ} {c d : ℝ} (hc : 0 < c)
    (hb : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t →
      c * (t - s) ≤ r t - r s ∧ r t - r s ≤ d * (t - s)) :
    StrictMonoOn r (Icc 0 L) := by
  intro s hs t ht hst
  have h := (hb s hs t ht hst.le).1
  have hp := mul_pos hc (sub_pos.mpr hst)
  linarith only [h, hp]

theorem param_endpoint {L L' : ℝ} {r : ℝ → ℝ} (hL : 0 ≤ L)
    (hb : BijOn r (Icc 0 L) (Icc 0 L')) (hm : StrictMonoOn r (Icc 0 L)) :
    r L = L' := by
  have htop := hb.mapsTo ⟨hL, le_rfl⟩
  have hL' : 0 ≤ L' := (hb.mapsTo ⟨le_rfl, hL⟩).1.trans (hb.mapsTo ⟨le_rfl, hL⟩).2
  obtain ⟨t, ht, he⟩ := hb.surjOn ⟨hL', le_rfl⟩
  exact le_antisymm htop.2 (he ▸ hm.monotoneOn ht ⟨hL, le_rfl⟩ ht.2)

theorem measurable_rParam_slice (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ω : Config) (z : Vertex) : Measurable (rParam L B ω z) := by
  have hd : ∀ x y, Measurable (fun p : Config × ℝ =>
      deriv (fun r => B ω r x y) p.2) := fun x y =>
    (measurable_deriv _).comp measurable_snd
  exact (Marked.measurable_rParam (B := fun _ => B ω) hd L z).comp (measurable_const.prodMk measurable_id : Measurable (fun t : ℝ => (ω, t)))

theorem fibre_lintegral {L L' : ℝ} {l : Config → ℝ} {B : Config → ℝ → Cocycle}
    {ω : Config} {z : Vertex} (hL : 0 ≤ L)
    (hbd : ∀ᵐ t ∂volume.restrict (Ioo 0 L),
      (Marked.shiftConst z)⁻¹ ≤ mShift B ω z t ∧ mShift B ω z t ≤ Marked.shiftConst z)
    (hbij : BijOn (rParam l B ω z) (Icc 0 L) (Icc 0 L'))
    (hb : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t →
      (Marked.shiftConst z)⁻¹ * (t - s) ≤ rParam l B ω z t - rParam l B ω z s ∧
      rParam l B ω z t - rParam l B ω z s ≤ Marked.shiftConst z * (t - s))
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p in Ioo 0 L ×ˢ (univ : Set ℝ),
      f (rParam l B ω z p.1, (p.2 - Profile B ω p.1 z) / mShift B ω z p.1)) =
    ∫⁻ p in Ioo 0 L' ×ˢ (univ : Set ℝ), f p := by
  have hc := inv_pos.mpr (Marked.shiftConst_pos z)
  have hmono := param_strictMono hc hb
  have hend := param_endpoint hL hbij hmono
  have ha : Measurable (fun t => Profile B ω t z) := measurable_deriv _
  have hm := measurable_speed B ω z
  have hr := measurable_rParam_slice l B ω z
  by_cases hpos : 0 < L
  · have hmap := Marked.map_fibre hpos hc ha hm hr hbd (fun _ _ => rfl) hend hbij.image_eq
    have hΦ : Measurable (fun p : ℝ × ℝ =>
        (rParam l B ω z p.1, (p.2 - Profile B ω p.1 z) / mShift B ω z p.1)) :=
      (hr.comp measurable_fst).prodMk
        ((measurable_snd.sub (ha.comp measurable_fst)).div (hm.comp measurable_fst))
    have he := (lintegral_map (μ := (volume.restrict (Ioo 0 L)).prod volume) hf hΦ).symm
    rw [hmap] at he
    simpa only [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod] using he
  · have hzero : L = 0 := le_antisymm (le_of_not_gt hpos) hL
    have hzero' : L' = 0 := by
      rw [hzero, rParam_zero] at hend
      exact hend.symm
    simp only [hzero, hzero', Ioo_self, empty_prod, Measure.restrict_empty, lintegral_zero_measure]

end VarParamCovarianceAux

theorem Route.F726 (hF719 : Stmt.F719) (hF502 : Stmt.F502) : Stmt.F726 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD z f hf
  have hcov := hF502 P hP hμ hQ hC hJ hO
  have hcovz := (hP.ergodic.1 z).quasiMeasurePreserving.ae hcov
  have hinner : ∀ᵐ ω ∂P,
      (∑' ρ : jumpSetIntPlus P μ J O Ms Xint ω,
        ∫⁻ p in Ioo 0 (D.L ω ρ) ×ˢ (univ : Set ℝ),
          f (latticeShift z ω, ρ, rParam (D.lAt ρ) (D.bAt ρ) ω z p.1,
            (p.2 - Profile (D.bAt ρ) ω p.1 z) / mShift (D.bAt ρ) ω z p.1)) =
      (∑' ρ : jumpSetIntPlus P μ J O Ms Xint (latticeShift z ω),
        ∫⁻ p in Ioo 0 (D.L (latticeShift z ω) ρ) ×ˢ (univ : Set ℝ),
          f (latticeShift z ω, ρ, p.1, p.2)) := by
    filter_upwards [hF719 P hP hμ hQ hC hJ hO Ms Xint D hD z,
      hD.length, hcov, hcovz] with ω h719 hL hc hcz
    have hforward : ∀ {r}, r ∈ jumpSetIntPlus P μ J O Ms Xint ω →
        r ∈ jumpSetIntPlus P μ J O Ms Xint (latticeShift z ω) :=
      VarParamCovarianceAux.jump_mem_shift_of_covariance
        (fun r hr x => (hc z r hr 0 x).1)
        (fun r hr x => (hc z r hr 0 x).2.1)
        (fun r hr x y => (hc z r hr x y).2.2.2.2.1)
        (fun r hr x y => (hc z r hr x y).2.2.2.2.2.1)
    have hbackward : ∀ {r}, r ∈ jumpSetIntPlus P μ J O Ms Xint (latticeShift z ω) →
        r ∈ jumpSetIntPlus P μ J O Ms Xint ω := by
      intro r hr
      have hh := VarParamCovarianceAux.jump_mem_shift_of_covariance
        (fun r hr x => (hcz (-z) r hr 0 x).1)
        (fun r hr x => (hcz (-z) r hr 0 x).2.1)
        (fun r hr x y => (hcz (-z) r hr x y).2.2.2.2.1)
        (fun r hr x y => (hcz (-z) r hr x y).2.2.2.2.2.1) hr
      simpa only [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero] using hh
    let e : jumpSetIntPlus P μ J O Ms Xint ω ≃
        jumpSetIntPlus P μ J O Ms Xint (latticeShift z ω) :=
      { toFun := fun r => ⟨r, hforward r.property⟩
        invFun := fun r => ⟨r, hbackward r.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Eq.trans ?_ (e.tsum_eq (fun r => ∫⁻ p in Ioo 0 (D.L (latticeShift z ω) r) ×ˢ (univ : Set ℝ),
      f (latticeShift z ω, r, p.1, p.2)))
    apply tsum_congr
    intro r
    have hh := h719 r r.property
    have hb := hh.2.2
    rw [← VarParamCovarianceAux.shiftConst_eq_pow] at hh hb
    exact VarParamCovarianceAux.fibre_lintegral (hL r r.property).1 hh.1 hh.2.1 hb
      _ (hf.comp (measurable_const.prodMk (measurable_const.prodMk
        (measurable_fst.prodMk measurable_snd))))
  refine (lintegral_congr_ae hinner).trans ?_
  have he : MeasurableEmbedding (latticeShift z) := by
    rw [latticeShift_eq_shift]
    exact (Shape.shift z).measurableEmbedding
  exact (hP.ergodic.1 z).lintegral_comp_emb he (fun ω =>
    ∑' ρ : jumpSetIntPlus P μ J O Ms Xint ω,
      ∫⁻ p in Ioo 0 (D.L ω ρ) ×ˢ (univ : Set ℝ), f (ω, ρ, p.1, p.2))

end AhlbergHoffman.A2.PartF
