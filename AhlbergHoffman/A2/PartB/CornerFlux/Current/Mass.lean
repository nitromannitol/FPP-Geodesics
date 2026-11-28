/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Orbit
public import AhlbergHoffman.A2.PartB.CornerFlux.Profiles

/-!
# The current has finite mass

For a variation path the profile difference of two vertices is integrable in the parameter, with
integral of its absolute value at most four times the passage time.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

namespace Cur

variable {ω : Config} {Ga Gb : Config → Vertex → Ray}
  {L : Config → ℝ} {B : Config → ℝ → Cocycle}
  {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}

theorem integrableOn_profile_diff
    (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hmeas : ∀ x, Measurable (fun t => Profile B ω t x)) (x y : Vertex) :
    IntegrableOn (fun t => Profile B ω t y - Profile B ω t x) (Ioc 0 (L ω)) := by
  have hL : 0 ≤ L ω := hω.length_pos.le
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_coordinate (s := Icc 0 (L ω)) hω.additive
    (fun e u v hu hv => hω.edge_lipschitz e u v hu hv) x y
  have hbx := hω.boundedVariation_coordinate 0 x
  have hby := hω.boundedVariation_coordinate 0 y
  have hbx' : BoundedVariationOn (fun t => B ω t 0 x) (uIcc 0 (L ω)) := by
    rwa [uIcc_of_le hL]
  have hby' : BoundedVariationOn (fun t => B ω t 0 y) (uIcc 0 (L ω)) := by
    rwa [uIcc_of_le hL]
  have hae : ∀ᵐ t ∂volume, t ∈ Ioo 0 (L ω) →
      Profile B ω t y - Profile B ω t x = deriv (fun r => B ω r x y) t := by
    filter_upwards [hbx'.ae_differentiableAt_of_mem_uIcc,
      hby'.ae_differentiableAt_of_mem_uIcc] with t hx hy ht
    have htm : t ∈ uIcc 0 (L ω) := by rw [uIcc_of_le hL]; exact ⟨ht.1.le, ht.2.le⟩
    have heq : (fun r => B ω r x y) =ᶠ[𝓝 t] fun r => B ω r 0 y - B ω r 0 x := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
      exact (hω.additive r hr).eq_sub x y
    rw [heq.deriv_eq]
    exact ((hy htm).hasDerivAt.sub (hx htm).hasDerivAt).deriv.symm
  refine Measure.integrableOn_of_bounded (M := K) (by simp)
    ((hmeas y).sub (hmeas x)).aestronglyMeasurable ?_
  have h1 : ∀ᵐ t ∂volume.restrict (Ioc 0 (L ω)), t ∈ Ioo 0 (L ω) →
      Profile B ω t y - Profile B ω t x = deriv (fun r => B ω r x y) t :=
    ae_restrict_of_ae hae
  have h2 : ∀ᵐ t ∂volume.restrict (Ioc 0 (L ω)), t ≠ L ω := by
    refine ae_restrict_of_ae ?_
    simpa using (Set.countable_singleton (L ω)).ae_notMem (volume : Measure ℝ)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, h1, h2] with t ht h h2
  have htm : t ∈ Ioo 0 (L ω) := ⟨ht.1, lt_of_le_of_ne ht.2 h2⟩
  rw [h htm]
  exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds htm.1 htm.2) hK

theorem lintegral_abs_profile_le
    (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hmeas : ∀ x, Measurable (fun t => Profile B ω t x)) (x y : Vertex) :
    ∫⁻ t in Ioo 0 (L ω), ENNReal.ofReal |Profile B ω t y - Profile B ω t x| ≤
      ENNReal.ofReal (4 * (passageTime ω x y : ℝ)) := by
  have hint := (integrableOn_profile_diff hω hmeas x y).abs
  have h1 : ∫⁻ t in Ioo 0 (L ω), ENNReal.ofReal |Profile B ω t y - Profile B ω t x| =
      ENNReal.ofReal (∫ t in (0:ℝ)..(L ω), |Profile B ω t y - Profile B ω t x|) := by
    rw [intervalIntegral.integral_of_le hω.length_pos.le,
      ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun t => abs_nonneg _)]
    exact setLIntegral_congr Ioo_ae_eq_Ioc
  rw [h1]
  exact ENNReal.ofReal_le_ofReal (derivative_integrals hω x y).1

end Cur

open Contour in
theorem levelMeasure_outSet_lt_top (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga Gb : Config → Vertex → Ray}
    {L : Config → ℝ} {B : Config → ℝ → Cocycle} {τ : Config → ℕ → ℝ}
    {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (i : Fin 4) : levelMeasure P L (OutSet L B i) < ∞ := by
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hO := measurableSet_outSet hd hL i
  rw [Marked.levelMeasure_apply hL hO]
  have hT := (integrable_passageTime_of_moment' hP.moment (corner 0 i) (corner 0 (i + 1))).const_mul 4
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hT.lintegral_lt_top
  filter_upwards [hpath] with ω hω
  have hmeas : ∀ x, Measurable (fun t => Profile B ω t x) := fun x =>
    (hd 0 x).comp measurable_prodMk_left
  refine le_trans ?_ (Cur.lintegral_abs_profile_le hω hmeas (corner 0 i) (corner 0 (i + 1)))
  unfold Marked.slab
  rw [Measure.prod_apply (measurable_prodMk_left hO)]
  refine lintegral_mono fun t => ?_
  calc volume (Prod.mk t ⁻¹' (Prod.mk ω ⁻¹' OutSet L B i))
      ≤ volume (Ioo (Profile B ω t (corner 0 (i + 1))) (Profile B ω t (corner 0 i))) := by
        refine measure_mono fun s hs => ?_
        exact ⟨hs.2.2.2, hs.2.2.1⟩
    _ ≤ _ := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_le_ofReal (neg_le_abs _ |>.trans' (by linarith))

end AhlbergHoffman.A2.PartB.CornerFlux
