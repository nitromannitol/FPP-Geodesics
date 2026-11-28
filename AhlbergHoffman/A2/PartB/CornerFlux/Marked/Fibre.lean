/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Param

/-!
# The fibrewise marked shift preserves the level slab measure

For a measurable shift `a`, a positive speed `m` and `r t = ∫₀ᵗ m`, the map
`(t, s) ↦ (r t, (s - a t) / m t)` sends `Lebesgue` on `(0, ℓ) × ℝ` to Lebesgue on `(0, ℓ') × ℝ`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux.Marked

theorem volume_preimage_affine_div {a m : ℝ} (hm : 0 < m) (E : Set ℝ) :
    volume ((fun s : ℝ => (s - a) / m) ⁻¹' E) = ENNReal.ofReal m * volume E := by
  have h : (fun s : ℝ => (s - a) / m) ⁻¹' E =
      (fun s : ℝ => s + (-a)) ⁻¹' ((fun x : ℝ => m⁻¹ * x) ⁻¹' E) := by
    ext s
    simp only [mem_preimage]
    rw [show (s - a) / m = m⁻¹ * (s + -a) by ring]
  rw [h, measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero hm.ne'),
    inv_inv, abs_of_pos hm]

theorem map_scale {a m : ℝ → ℝ} (ha : Measurable a) (hm : Measurable m) {I : Set ℝ}
    (hpos : ∀ᵐ t ∂volume.restrict I, 0 < m t) :
    Measure.map (fun y : ℝ × ℝ => (y.1, (y.2 - a y.1) / m y.1)) ((volume.restrict I).prod volume) =
      ((volume.restrict I).withDensity (fun t => ENNReal.ofReal (m t))).prod volume := by
  have hΦ : Measurable (fun y : ℝ × ℝ => (y.1, (y.2 - a y.1) / m y.1)) :=
    measurable_fst.prodMk ((measurable_snd.sub (ha.comp measurable_fst)).div
      (hm.comp measurable_fst))
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hΦ hA, Measure.prod_apply (hΦ hA), Measure.prod_apply hA,
    lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal (measurable_measure_prodMk_left hA)]
  refine lintegral_congr_ae ?_
  filter_upwards [hpos] with t ht
  have := volume_preimage_affine_div (a := a t) ht (Prod.mk t ⁻¹' A)
  exact this

variable {ℓ ℓ' c d : ℝ} {a m r : ℝ → ℝ}

theorem map_fibre (hℓ : 0 < ℓ) (hc : 0 < c) (ha : Measurable a) (hm : Measurable m)
    (hr : Measurable r)
    (hbd : ∀ᵐ t ∂volume.restrict (Ioo 0 ℓ), c ≤ m t ∧ m t ≤ d)
    (hrdef : ∀ t ∈ Icc 0 ℓ, r t = ∫ x in (0 : ℝ)..t, m x)
    (hlen : r ℓ = ℓ') (himg : r '' Icc 0 ℓ = Icc 0 ℓ') :
    Measure.map (fun y : ℝ × ℝ => (r y.1, (y.2 - a y.1) / m y.1))
        ((volume.restrict (Ioo 0 ℓ)).prod volume) =
      (volume.restrict (Ioo 0 ℓ')).prod volume := by
  have hpos : ∀ᵐ t ∂volume.restrict (Ioo 0 ℓ), 0 < m t := by
    filter_upwards [hbd] with t ht using hc.trans_le ht.1
  have hΦ : Measurable (fun y : ℝ × ℝ => (y.1, (y.2 - a y.1) / m y.1)) :=
    measurable_fst.prodMk ((measurable_snd.sub (ha.comp measurable_fst)).div
      (hm.comp measurable_fst))
  have hcomp : (fun y : ℝ × ℝ => (r y.1, (y.2 - a y.1) / m y.1)) =
      Prod.map r id ∘ (fun y : ℝ × ℝ => (y.1, (y.2 - a y.1) / m y.1)) := rfl
  rw [hcomp, ← Measure.map_map (hr.prodMap measurable_id) hΦ, map_scale ha hm hpos,
    ← Measure.map_prod_map _ _ hr measurable_id, Measure.map_id,
    map_param_withDensity hℓ hc hm hr hbd hrdef hlen himg]

end AhlbergHoffman.A2.PartB.CornerFlux.Marked
