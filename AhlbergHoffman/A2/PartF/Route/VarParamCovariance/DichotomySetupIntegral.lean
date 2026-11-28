/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.DichotomySetupShift
public import AhlbergHoffman.A2.PartE.Route.CrossOrbit
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Composition of integrated shifted speeds

A deterministic change of variables for the increasing parameter bijection.
The speed identity is an explicit almost-everywhere premise of this calculus
lemma; the route derives it at the good times before applying this lemma.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

/-- Shifted speeds are measurable for every fixed environment. -/
theorem measurable_mShift_fibre (B : Config → ℝ → Cocycle) (ω : Config) (z : Vertex) :
    Measurable (fun t => mShift B ω z t) := by
  unfold mShift
  exact Measurable.tsum fun e => measurable_const.mul (continuous_abs.measurable.comp (measurable_deriv _))

/-- Integrated shifted speeds are measurable for every fixed environment. -/
theorem measurable_rParam_fibre (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ω : Config) (z : Vertex) : Measurable (rParam L B ω z) := by
  have hG : Measurable (fun q : ℝ × ℝ => mShift B ω z q.2) :=
    (measurable_mShift_fibre B ω z).comp measurable_snd
  have h1 := Marked.measurable_setIntegral_Ioc hG (lo := fun _ => (0 : ℝ)) (hi := fun p => p)
    measurable_const measurable_id
  have h2 := Marked.measurable_setIntegral_Ioc hG (lo := fun p => p) (hi := fun _ => (0 : ℝ))
    measurable_id measurable_const
  exact h1.sub h2

/-- A change of variables integrates the speed composition law, including endpoints. -/
theorem rParam_comp_of_speed_comp {L : Config → ℝ} {B : Config → ℝ → Cocycle}
    {ω : Config} {z w : Vertex} {c d c' d' c₃ d₃ : ℝ}
    (hL : 0 < L ω) (hc : 0 < c)
    (hbd : ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)), c ≤ mShift B ω z t ∧ mShift B ω z t ≤ d)
    (hbd' : ∀ᵐ t ∂volume.restrict (Ioo 0 (L (latticeShift z ω))),
      c' ≤ mShift B (latticeShift z ω) w t ∧ mShift B (latticeShift z ω) w t ≤ d')
    (hbd3 : ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)),
      c₃ ≤ mShift B ω (z + w) t ∧ mShift B ω (z + w) t ≤ d₃)
    (hb : BijOn (rParam L B ω z) (Icc 0 (L ω)) (Icc 0 (L (latticeShift z ω))))
    (hlen : rParam L B ω z (L ω) = L (latticeShift z ω))
    (h4 : ∀ᵐ v ∂volume.restrict (Ioo 0 (L ω)),
      mShift B (latticeShift z ω) w (rParam L B ω z v) * mShift B ω z v = mShift B ω (z + w) v)
    {t : ℝ} (ht : t ∈ Icc 0 (L ω)) :
    rParam L B (latticeShift z ω) w (rParam L B ω z t) = rParam L B ω (z + w) t := by
  have himg := hb.image_eq
  have hm : Measurable (fun t => mShift B ω z t) := measurable_mShift_fibre B ω z
  have hm' : Measurable (fun u => mShift B (latticeShift z ω) w u) :=
    measurable_mShift_fibre B (latticeShift z ω) w
  have hm3 : Measurable (fun t => mShift B ω (z + w) t) := measurable_mShift_fibre B ω (z + w)
  have hr : Measurable (fun t => rParam L B ω z t) := measurable_rParam_fibre L B ω z
  have hmap := Marked.map_param_withDensity hL hc hm hr hbd
    (fun t _ => rfl) hlen himg
  have hx := hb.mapsTo ht
  set x := rParam L B ω z t with hxdef
  -- strict monotonicity of the shifted parameter on `[0, L ω]`
  have hsub := fun {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L ω) =>
    Marked.sub_ge_of_bounds (r := fun t => rParam L B ω z t) hm hbd (fun t _ => rfl) hs hst ht
  have hstrict : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ L ω → rParam L B ω z s < rParam L B ω z t := by
    intro s t hs hst ht
    have hh := hsub hs hst.le ht
    nlinarith only [hh, mul_pos hc (sub_pos.2 hst)]
  have hiff : ∀ v ∈ Ioo 0 (L ω), rParam L B ω z v < x ↔ v < t := by
    intro v hv
    constructor
    · intro h
      by_contra hvt
      push Not at hvt
      have hle : x ≤ rParam L B ω z v := by
        rcases hvt.eq_or_lt with h' | h'
        · rw [hxdef, h']
        · exact (hstrict ht.1 h' hv.2.le).le
      exact absurd h (not_lt.2 hle)
    · intro h; exact hstrict hv.1.le h ht.2
  -- the integral of the shifted speed of `θ_z ω` up to `x`
  have hint : IntegrableOn (fun u => mShift B (latticeShift z ω) w u) (Ioc 0 x) :=
    (Marked.integrableOn_of_bounds hm' hbd').mono_set (Ioc_subset_Ioc le_rfl hx.2)
  have hint3 : IntegrableOn (fun u => mShift B ω (z + w) u) (Ioc 0 t) :=
    (Marked.integrableOn_of_bounds hm3 hbd3).mono_set (Ioc_subset_Ioc le_rfl ht.2)
  have hA := PartE.crossOrbit_ofReal_rParam (L := L) (B := B) w hx.1 hint
  have hg : Measurable ((Iio x).indicator
      (fun u => ENNReal.ofReal (mShift B (latticeShift z ω) w u))) :=
    (hm'.ennreal_ofReal).indicator measurableSet_Iio
  have hB : ∫⁻ u in Ioo 0 x, ENNReal.ofReal (mShift B (latticeShift z ω) w u) =
      ∫⁻ u in Ioo 0 (L (latticeShift z ω)), (Iio x).indicator
        (fun u => ENNReal.ofReal (mShift B (latticeShift z ω) w u)) u := by
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    congr 2
    ext u
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans_le hx.2⟩
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
  have hC : ∫⁻ u in Ioo 0 (L (latticeShift z ω)), (Iio x).indicator
        (fun u => ENNReal.ofReal (mShift B (latticeShift z ω) w u)) u =
      ∫⁻ v in Ioo 0 (L ω), ENNReal.ofReal (mShift B ω z v) *
        (Iio x).indicator (fun u => ENNReal.ofReal (mShift B (latticeShift z ω) w u))
          (rParam L B ω z v) := by
    rw [← hmap, lintegral_map hg hr]
    exact lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal (hg.comp hr)
  have hD : ∫⁻ v in Ioo 0 (L ω), ENNReal.ofReal (mShift B ω z v) *
        (Iio x).indicator (fun u => ENNReal.ofReal (mShift B (latticeShift z ω) w u))
          (rParam L B ω z v) =
      ∫⁻ v in Ioo 0 (L ω), (Iio t).indicator
        (fun v => ENNReal.ofReal (mShift B ω (z + w) v)) v := by
    refine lintegral_congr_ae ?_
    filter_upwards [h4, ae_restrict_mem measurableSet_Ioo] with v hv hvm
    by_cases hlt : v < t
    · have : rParam L B ω z v < x := (hiff v hvm).2 hlt
      rw [indicator_of_mem (show rParam L B ω z v ∈ Iio x from this),
        indicator_of_mem (show v ∈ Iio t from hlt), ← ENNReal.ofReal_mul (Cur.mShift_nonneg _ _ _ _),
        mul_comm, hv]
    · have : ¬ rParam L B ω z v < x := fun h => hlt ((hiff v hvm).1 h)
      rw [indicator_of_notMem (show rParam L B ω z v ∉ Iio x from this),
        indicator_of_notMem (show v ∉ Iio t from hlt), mul_zero]
  have hE : ∫⁻ v in Ioo 0 (L ω), (Iio t).indicator
        (fun v => ENNReal.ofReal (mShift B ω (z + w) v)) v =
      ENNReal.ofReal (rParam L B ω (z + w) t) := by
    rw [PartE.crossOrbit_ofReal_rParam (L := L) (B := B) (z + w) ht.1 hint3,
      lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have : Iio t ∩ Ioo 0 (L ω) = Ioo 0 t := by
      ext u
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans_le ht.2⟩
    rw [this]
  have hfin : ENNReal.ofReal (rParam L B (latticeShift z ω) w x) =
      ENNReal.ofReal (rParam L B ω (z + w) t) := by
    rw [hA, hB, hC, hD, hE]
  have h0 : 0 ≤ rParam L B (latticeShift z ω) w x := by
    unfold rParam
    exact intervalIntegral.integral_nonneg hx.1 fun u _ => Cur.mShift_nonneg _ _ _ _
  have h0' : 0 ≤ rParam L B ω (z + w) t := by
    unfold rParam
    exact intervalIntegral.integral_nonneg ht.1 fun u _ => Cur.mShift_nonneg _ _ _ _
  exact (ENNReal.ofReal_eq_ofReal_iff h0 h0').1 hfin

end VarParamCovarianceAux
end AhlbergHoffman.A2.PartF
