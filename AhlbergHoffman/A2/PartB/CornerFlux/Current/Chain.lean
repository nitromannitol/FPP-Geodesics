/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Marked

/-!
# The chain rule for the change of origin

For a configuration `ω` with a variation path, almost every parameter `t` has the shifted speed
`m_z(t)` in `[K⁻¹, K]`, the shifted parameter `r_z(t)` strictly inside the variation interval of
`θ_z ω`, and, for every coordinate pair `(x, y)`, the derivative identity
`F'(r_z t) · m_z(t) = G'(t)` where `F` is the coordinate of `θ_z ω` and `G` that of `ω` shifted.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

namespace Cur

variable {ω : Config} {Ga Gb : Config → Vertex → Ray}
  {L : Config → ℝ} {B : Config → ℝ → Cocycle}
  {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}

/-- Pulling an almost-everywhere statement back along the shifted parameter. -/
theorem ae_comp_rParam
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    {z : Vertex} (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hlen : rParam L B ω z (L ω) = L (latticeShift z ω))
    (himg : rParam L B ω z '' Icc 0 (L ω) = Icc 0 (L (latticeShift z ω)))
    {Q : ℝ → Prop} (hQ : ∀ᵐ u ∂volume.restrict (Ioo 0 (L (latticeShift z ω))), Q u) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)), Q (rParam L B ω z t) := by
  have hsec : ∀ {f : Config × ℝ → ℝ}, Measurable f → Measurable (fun t => f (ω, t)) :=
    fun hf => hf.comp measurable_prodMk_left
  have hspeed : ∀ e, Measurable (Marked.speedE (B ω) e) := fun e =>
    continuous_abs.measurable.comp (hsec (Marked.measurable_deriv_edge hd e))
  have hbd := Marked.speed_bounds hω hspeed z
  have hK := Marked.shiftConst_pos z
  have hbd' : ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)),
      (Marked.shiftConst z)⁻¹ ≤ mShift B ω z t ∧ mShift B ω z t ≤ Marked.shiftConst z :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hbd
  have hm : Measurable (fun t => mShift B ω z t) := hsec (Marked.measurable_mShift hd z)
  have hr : Measurable (fun t => rParam L B ω z t) := hsec (Marked.measurable_rParam hd L z)
  have hmap := Marked.map_param_withDensity hω.length_pos (inv_pos.2 hK) hm hr hbd'
    (fun t _ => rfl) hlen himg
  have h1 : ∀ᵐ u ∂(Measure.map (fun t => rParam L B ω z t)
      ((volume.restrict (Ioo 0 (L ω))).withDensity (fun t => ENNReal.ofReal (mShift B ω z t)))),
        Q u := by
    rw [hmap]; exact hQ
  have h2 := ae_of_ae_map hr.aemeasurable h1
  have hac := withDensity_absolutelyContinuous'
    (μ := volume.restrict (Ioo 0 (L ω)))
    (f := fun t => ENNReal.ofReal (mShift B ω z t)) hm.ennreal_ofReal.aemeasurable
    (by
      filter_upwards [hbd'] with t ht
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact lt_of_lt_of_le (inv_pos.2 hK) ht.1)
  exact hac.ae_le h2

/-- The shifted parameter maps the open variation interval into the open variation interval of the
shifted configuration. -/
theorem rParam_mem_Ioo
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    {z : Vertex} (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hlen : rParam L B ω z (L ω) = L (latticeShift z ω)) {t : ℝ} (ht : t ∈ Ioo 0 (L ω)) :
    rParam L B ω z t ∈ Ioo 0 (L (latticeShift z ω)) := by
  have hsec : ∀ {f : Config × ℝ → ℝ}, Measurable f → Measurable (fun t => f (ω, t)) :=
    fun hf => hf.comp measurable_prodMk_left
  have hspeed : ∀ e, Measurable (Marked.speedE (B ω) e) := fun e =>
    continuous_abs.measurable.comp (hsec (Marked.measurable_deriv_edge hd e))
  have hbd := Marked.speed_bounds hω hspeed z
  have hK := Marked.shiftConst_pos z
  have hbd' : ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)),
      (Marked.shiftConst z)⁻¹ ≤ mShift B ω z t ∧ mShift B ω z t ≤ Marked.shiftConst z :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hbd
  have hm : Measurable (fun t => mShift B ω z t) := hsec (Marked.measurable_mShift hd z)
  have hsub := fun {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L ω) =>
    Marked.sub_ge_of_bounds (r := fun t => rParam L B ω z t) hm hbd' (fun t _ => rfl) hs hst ht
  have h0 : rParam L B ω z 0 = 0 := rParam_zero L B ω z
  have a1 := hsub (le_refl 0) ht.1.le ht.2.le
  have a2 := hsub ht.1.le ht.2.le le_rfl
  simp only [h0, hlen] at a1 a2
  have hc := inv_pos.2 hK
  constructor
  · nlinarith [mul_pos hc ht.1]
  · nlinarith [mul_pos hc (sub_pos.2 ht.2)]

/-- The derivative identity for the change of origin, for every coordinate pair at once. -/
theorem ae_deriv_chain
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
      ((Marked.shiftConst z)⁻¹ ≤ mShift B ω z t ∧ mShift B ω z t ≤ Marked.shiftConst z) ∧
      ∀ x y, deriv (fun r => B (latticeShift z ω) r x y) (rParam L B ω z t) *
          mShift B ω z t = deriv (fun r => B ω r (x + z) (y + z)) t := by
  have hsec : ∀ {f : Config × ℝ → ℝ}, Measurable f → Measurable (fun t => f (ω, t)) :=
    fun hf => hf.comp measurable_prodMk_left
  have hspeed : ∀ e, Measurable (Marked.speedE (B ω) e) := fun e =>
    continuous_abs.measurable.comp (hsec (Marked.measurable_deriv_edge hd e))
  have hbd := Marked.speed_bounds hω hspeed z
  have hbd' : ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)),
      (Marked.shiftConst z)⁻¹ ≤ mShift B ω z t ∧ mShift B ω z t ≤ Marked.shiftConst z :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hbd
  have hm : Measurable (fun t => mShift B ω z t) := hsec (Marked.measurable_mShift hd z)
  have hI : IntervalIntegrable (fun t => mShift B ω z t) volume 0 (L ω) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hω.length_pos.le]
    exact Marked.integrableOn_of_bounds hm hbd'
  have hder : ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)),
      HasDerivAt (fun t => rParam L B ω z t) (mShift B ω z t) t := by
    have h := hI.ae_hasDerivAt_integral
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h] with t ht htm
    exact ht (by rw [uIcc_of_le hω.length_pos.le]; exact ⟨htm.1.le, htm.2.le⟩) 0
      (by rw [uIcc_of_le hω.length_pos.le]; exact ⟨le_rfl, hω.length_pos.le⟩)
  have hdiff : ∀ᵐ u ∂volume.restrict (Ioo 0 (L (latticeShift z ω))),
      ∀ x y, DifferentiableAt ℝ (fun r => B (latticeShift z ω) r x y) u := by
    have hL := hω'.length_pos.le
    have : ∀ x y, ∀ᵐ u ∂volume.restrict (Ioo 0 (L (latticeShift z ω))),
        DifferentiableAt ℝ (fun r => B (latticeShift z ω) r x y) u := by
      intro x y
      have hbv : BoundedVariationOn (fun t => B (latticeShift z ω) t x y)
          (uIcc 0 (L (latticeShift z ω))) := by
        rw [uIcc_of_le hL]; exact hω'.boundedVariation_coordinate x y
      have := hbv.ae_differentiableAt_of_mem_uIcc
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [this] with u hu hum
      exact hu (by rw [uIcc_of_le hL]; exact ⟨hum.1.le, hum.2.le⟩)
    exact ae_all_iff.2 fun x => ae_all_iff.2 (this x)
  have hpull := ae_comp_rParam hd hω hlen himg hdiff
  filter_upwards [hbd', hder, hpull, (ae_restrict_mem measurableSet_Ioo)] with t hb hdt hdf htm
  refine ⟨hb, fun x y => ?_⟩
  have hF := (hdf x y).hasDerivAt
  have hc := HasDerivAt.comp t hF hdt
  have hev : (fun r => B ω r (x + z) (y + z)) =ᶠ[𝓝 t]
      ((fun r => B (latticeShift z ω) r x y) ∘ fun t => rParam L B ω z t) := by
    filter_upwards [Icc_mem_nhds htm.1 htm.2] with r hr
    exact (hcov r hr x y).symm
  rw [hev.deriv_eq, hc.deriv]

end Cur

end AhlbergHoffman.A2.PartB.CornerFlux
