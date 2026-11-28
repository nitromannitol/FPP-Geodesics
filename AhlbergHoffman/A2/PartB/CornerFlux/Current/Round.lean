/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Trans

/-!
# The marked shifts by `z` and `-z` are inverse

For almost every parameter, the shifted speeds multiply to one, and the shifted parameters are
inverse to each other.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

namespace Cur

variable {ω : Config} {Ga Gb : Config → Vertex → Ray}
  {L : Config → ℝ} {B : Config → ℝ → Cocycle}
  {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}

theorem edgeHead_shift (e : EdgeIndex) (z : Vertex) :
    edgeHead (e.1 + z, e.2) = edgeHead e + z := by
  unfold edgeHead
  exact add_right_comm _ _ _

theorem shiftEdge_neg (z : Vertex) (e : EdgeIndex) : shiftEdge (-z) e = (e.1 + z, e.2) := by
  simp [shiftEdge]

/-- The shifted speeds of `ω` and of `θ_z ω` multiply to one. -/
theorem ae_mShift_mul
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    {z : Vertex} (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hω' : VariationPath (latticeShift z ω) Ga Gb (L (latticeShift z ω)) (B (latticeShift z ω))
      (τ (latticeShift z ω)) (σ (latticeShift z ω)) (Ba (latticeShift z ω))
      (Bb (latticeShift z ω)))
    (hcov : ∀ t, t ∈ Icc 0 (L ω) → ∀ x y,
      B (latticeShift z ω) (rParam L B ω z t) x y = B ω t (x + z) (y + z))
    (hlen : rParam L B ω z (L ω) = L (latticeShift z ω))
    (himg : rParam L B ω z '' Icc 0 (L ω) = Icc 0 (L (latticeShift z ω))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)),
      mShift B (latticeShift z ω) (-z) (rParam L B ω z t) * mShift B ω z t = 1 := by
  have hsec : ∀ {f : Config × ℝ → ℝ}, Measurable f → Measurable (fun t => f (ω, t)) :=
    fun hf => hf.comp measurable_prodMk_left
  have hspeed : ∀ e, Measurable (Marked.speedE (B ω) e) := fun e =>
    continuous_abs.measurable.comp (hsec (Marked.measurable_deriv_edge hd e))
  have hsum := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self
    (Marked.ae_speedSum_eq_one hω hspeed)
  filter_upwards [ae_deriv_chain hd hω hω' hcov hlen himg, hsum] with t hc hs
  have hmpos : 0 < mShift B ω z t := lt_of_lt_of_le (inv_pos.2 (Marked.shiftConst_pos z)) hc.1.1
  have key : ∀ e : EdgeIndex,
      edgeCoeff (shiftEdge (-z) e) *
        |deriv (fun r => edgeValue (B (latticeShift z ω) r) e) (rParam L B ω z t)| *
        mShift B ω z t =
      edgeCoeff (e.1 + z, e.2) * Marked.speedE (B ω) (e.1 + z, e.2) t := by
    intro e
    have h := hc.2 e.1 (edgeHead e)
    have h' : deriv (fun r => edgeValue (B ω r) (e.1 + z, e.2)) t =
        deriv (fun r => edgeValue (B (latticeShift z ω) r) e) (rParam L B ω z t) *
          mShift B ω z t := by
      unfold edgeValue
      rw [edgeHead_shift]
      exact h.symm
    rw [shiftEdge_neg, mul_assoc]
    congr 1
    unfold Marked.speedE
    rw [h', abs_mul, abs_of_pos hmpos]
  have hreal : ∑' e, edgeCoeff e * Marked.speedE (B ω) e t = 1 := by
    rw [Marked.tsum_toReal_nonneg _ (fun e => mul_nonneg (edgeCoeff_pos e).le
      (Marked.speedE_nonneg _ e t)), hs]
    simp
  have e1 : mShift B (latticeShift z ω) (-z) (rParam L B ω z t) =
      ∑' e : EdgeIndex, edgeCoeff (shiftEdge (-z) e) *
        |deriv (fun r => edgeValue (B (latticeShift z ω) r) e) (rParam L B ω z t)| := rfl
  rw [e1, ← tsum_mul_right]
  simp_rw [key]
  let eq : EdgeIndex ≃ EdgeIndex :=
    Equiv.prodCongr (Equiv.addRight z) (Equiv.refl (Fin 2))
  have := Equiv.tsum_eq eq (fun e' => edgeCoeff e' * Marked.speedE (B ω) e' t)
  rw [← hreal]
  exact this

theorem mShift_nonneg (B : Config → ℝ → Cocycle) (ω : Config) (z : Vertex) (t : ℝ) :
    0 ≤ mShift B ω z t :=
  tsum_nonneg fun _e => mul_nonneg (edgeCoeff_pos _).le (abs_nonneg _)

/-- The shifted parameters of `ω` and of `θ_z ω` are inverse to each other. -/
theorem rParam_rParam
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    {z : Vertex} (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hω' : VariationPath (latticeShift z ω) Ga Gb (L (latticeShift z ω)) (B (latticeShift z ω))
      (τ (latticeShift z ω)) (σ (latticeShift z ω)) (Ba (latticeShift z ω))
      (Bb (latticeShift z ω)))
    (hlen : rParam L B ω z (L ω) = L (latticeShift z ω))
    (himg : rParam L B ω z '' Icc 0 (L ω) = Icc 0 (L (latticeShift z ω)))
    (h4 : ∀ᵐ v ∂volume.restrict (Ioo 0 (L ω)),
      mShift B (latticeShift z ω) (-z) (rParam L B ω z v) * mShift B ω z v = 1)
    {t : ℝ} (ht : t ∈ Ioo 0 (L ω)) :
    rParam L B (latticeShift z ω) (-z) (rParam L B ω z t) = t := by
  have hsec : ∀ {f : Config × ℝ → ℝ}, Measurable f → Measurable (fun t => f (ω, t)) :=
    fun hf => hf.comp measurable_prodMk_left
  have hsec' : ∀ {f : Config × ℝ → ℝ}, Measurable f →
      Measurable (fun t => f (latticeShift z ω, t)) := fun hf => hf.comp measurable_prodMk_left
  have hspeed : ∀ e, Measurable (Marked.speedE (B ω) e) := fun e =>
    continuous_abs.measurable.comp (hsec (Marked.measurable_deriv_edge hd e))
  have hspeed' : ∀ e, Measurable (Marked.speedE (B (latticeShift z ω)) e) := fun e =>
    continuous_abs.measurable.comp (hsec' (Marked.measurable_deriv_edge hd e))
  have hK := Marked.shiftConst_pos z
  have hK' := Marked.shiftConst_pos (-z)
  have hbd : ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)),
      (Marked.shiftConst z)⁻¹ ≤ mShift B ω z t ∧ mShift B ω z t ≤ Marked.shiftConst z :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self (Marked.speed_bounds hω hspeed z)
  have hbd' : ∀ᵐ u ∂volume.restrict (Ioo 0 (L (latticeShift z ω))),
      (Marked.shiftConst (-z))⁻¹ ≤ mShift B (latticeShift z ω) (-z) u ∧
        mShift B (latticeShift z ω) (-z) u ≤ Marked.shiftConst (-z) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self
      (Marked.speed_bounds hω' hspeed' (-z))
  have hm : Measurable (fun t => mShift B ω z t) := hsec (Marked.measurable_mShift hd z)
  have hm' : Measurable (fun u => mShift B (latticeShift z ω) (-z) u) :=
    hsec' (Marked.measurable_mShift hd (-z))
  have hr : Measurable (fun t => rParam L B ω z t) := hsec (Marked.measurable_rParam hd L z)
  have hmap := Marked.map_param_withDensity hω.length_pos (inv_pos.2 hK) hm hr hbd
    (fun t _ => rfl) hlen himg
  have hx := rParam_mem_Ioo hd hω hlen ht
  set x := rParam L B ω z t with hxdef
  -- strict monotonicity of the shifted parameter on `[0, L ω]`
  have hsub := fun {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L ω) =>
    Marked.sub_ge_of_bounds (r := fun t => rParam L B ω z t) hm hbd (fun t _ => rfl) hs hst ht
  have hstrict : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ L ω → rParam L B ω z s < rParam L B ω z t := by
    intro s t hs hst ht
    have := hsub hs hst.le ht
    nlinarith [mul_pos (inv_pos.2 hK) (sub_pos.2 hst)]
  have hiff : ∀ v ∈ Ioo 0 (L ω), rParam L B ω z v < x ↔ v < t := by
    intro v hv
    constructor
    · intro h
      by_contra hvt
      push Not at hvt
      have hle : x ≤ rParam L B ω z v := by
        rcases hvt.eq_or_lt with h' | h'
        · rw [hxdef, h']
        · exact (hstrict ht.1.le h' hv.2.le).le
      exact absurd h (not_lt.2 hle)
    · intro h; exact hstrict hv.1.le h ht.2.le
  -- the integral of the shifted speed of `θ_z ω` up to `x`
  have hint : IntegrableOn (fun u => mShift B (latticeShift z ω) (-z) u) (Ioc 0 x) :=
    (Marked.integrableOn_of_bounds hm' hbd').mono_set (Ioc_subset_Ioc le_rfl hx.2.le)
  have hA : ENNReal.ofReal (rParam L B (latticeShift z ω) (-z) x) =
      ∫⁻ u in Ioo 0 x, ENNReal.ofReal (mShift B (latticeShift z ω) (-z) u) := by
    unfold rParam
    rw [intervalIntegral.integral_of_le hx.1.le, ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun u => mShift_nonneg _ _ _ _)]
    exact setLIntegral_congr Ioo_ae_eq_Ioc.symm
  have hg : Measurable ((Iio x).indicator
      (fun u => ENNReal.ofReal (mShift B (latticeShift z ω) (-z) u))) :=
    (hm'.ennreal_ofReal).indicator measurableSet_Iio
  have hB : ∫⁻ u in Ioo 0 x, ENNReal.ofReal (mShift B (latticeShift z ω) (-z) u) =
      ∫⁻ u in Ioo 0 (L (latticeShift z ω)), (Iio x).indicator
        (fun u => ENNReal.ofReal (mShift B (latticeShift z ω) (-z) u)) u := by
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    congr 2
    ext u
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hx.2⟩
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
  have hC : ∫⁻ u in Ioo 0 (L (latticeShift z ω)), (Iio x).indicator
        (fun u => ENNReal.ofReal (mShift B (latticeShift z ω) (-z) u)) u =
      ∫⁻ v in Ioo 0 (L ω), ENNReal.ofReal (mShift B ω z v) *
        (Iio x).indicator (fun u => ENNReal.ofReal (mShift B (latticeShift z ω) (-z) u))
          (rParam L B ω z v) := by
    rw [← hmap, lintegral_map hg hr]
    exact lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal (hg.comp hr)
  have hD : ∫⁻ v in Ioo 0 (L ω), ENNReal.ofReal (mShift B ω z v) *
        (Iio x).indicator (fun u => ENNReal.ofReal (mShift B (latticeShift z ω) (-z) u))
          (rParam L B ω z v) = ∫⁻ v in Ioo 0 (L ω), (Iio t).indicator (fun _ => (1 : ℝ≥0∞)) v := by
    refine lintegral_congr_ae ?_
    filter_upwards [h4, ae_restrict_mem measurableSet_Ioo] with v hv hvm
    by_cases hlt : v < t
    · have : rParam L B ω z v < x := (hiff v hvm).2 hlt
      rw [indicator_of_mem (show rParam L B ω z v ∈ Iio x from this),
        indicator_of_mem (show v ∈ Iio t from hlt), ← ENNReal.ofReal_mul (mShift_nonneg _ _ _ _),
        mul_comm, hv, ENNReal.ofReal_one]
    · have : ¬ rParam L B ω z v < x := fun h => hlt ((hiff v hvm).1 h)
      rw [indicator_of_notMem (show rParam L B ω z v ∉ Iio x from this),
        indicator_of_notMem (show v ∉ Iio t from hlt), mul_zero]
  have hE : ∫⁻ v in Ioo 0 (L ω), (Iio t).indicator (fun _ => (1 : ℝ≥0∞)) v = ENNReal.ofReal t := by
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have : Iio t ∩ Ioo 0 (L ω) = Ioo 0 t := by
      ext u
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans ht.2⟩
    rw [this, setLIntegral_const]
    simp [Real.volume_Ioo]
  have hfin : ENNReal.ofReal (rParam L B (latticeShift z ω) (-z) x) = ENNReal.ofReal t := by
    rw [hA, hB, hC, hD, hE]
  have h0 : 0 ≤ rParam L B (latticeShift z ω) (-z) x := by
    unfold rParam
    exact intervalIntegral.integral_nonneg hx.1.le fun u _ => mShift_nonneg _ _ _ _
  exact (ENNReal.ofReal_eq_ofReal_iff h0 ht.1.le).1 hfin

end Cur

end AhlbergHoffman.A2.PartB.CornerFlux
