/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Param
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# The weighted speed at the origin is one

The interval identity of a variation path, together with its Lipschitz coordinates, gives
`∑ e, c_e |∂ₜ b_t(e)| = 1` almost everywhere on `(0, ℓ)`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux.Marked

variable {ω : Config} {Ga Gb : Config → Vertex → Ray} {ℓ : ℝ} {B : ℝ → Cocycle}
  {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}

/-- The absolute derivative of an edge coordinate. -/
noncomputable def speedE (B : ℝ → Cocycle) (e : EdgeIndex) (r : ℝ) : ℝ :=
  |deriv (fun q => edgeValue (B q) e) r|

theorem speedE_nonneg (B : ℝ → Cocycle) (e : EdgeIndex) (r : ℝ) : 0 ≤ speedE B e r :=
  abs_nonneg _

theorem speedE_le (h : VariationPath ω Ga Gb ℓ B τ σ Ba Bb) (e : EdgeIndex) {r : ℝ}
    (hr : r ∈ Ioo 0 ℓ) : speedE B e r ≤ (edgeCoeff e)⁻¹ := by
  have hc : 0 ≤ (edgeCoeff e)⁻¹ := inv_nonneg.2 (edgeCoeff_pos e).le
  have hlip : LipschitzOnWith (edgeCoeff e)⁻¹.toNNReal (fun q => edgeValue (B q) e)
      (Icc 0 ℓ) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hc]
    exact h.edge_lipschitz e s t hs ht
  have := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hr.1 hr.2) hlip
  rw [Real.norm_eq_abs, Real.coe_toNNReal _ hc] at this
  exact this

theorem integrableOn_speedE (h : VariationPath ω Ga Gb ℓ B τ σ Ba Bb) (e : EdgeIndex)
    (hmeas : Measurable (speedE B e)) : IntegrableOn (speedE B e) (Ioc 0 ℓ) := by
  refine Measure.integrableOn_of_bounded (M := (edgeCoeff e)⁻¹) (by simp)
    hmeas.aestronglyMeasurable ?_
  have : ∀ᵐ r ∂volume.restrict (Ioo 0 ℓ), ‖speedE B e r‖ ≤ (edgeCoeff e)⁻¹ := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (speedE_nonneg B e r)]
    exact speedE_le h e hr
  exact ae_Ioc_of_ae_Ioo this

theorem lintegral_speedSum (h : VariationPath ω Ga Gb ℓ B τ σ Ba Bb)
    (hmeas : ∀ e, Measurable (speedE B e)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ℓ) :
    ∫⁻ x in Ioc a b, ∑' e, ENNReal.ofReal (edgeCoeff e * speedE B e x) =
      ENNReal.ofReal (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hI : ∀ e, IntegrableOn (fun x => edgeCoeff e * speedE B e x) (Ioc a b) := fun e =>
    ((integrableOn_speedE h e (hmeas e)).mono_set (Ioc_subset_Ioc ha hb)).const_mul _
  have hnn : ∀ e, 0 ≤ ∫ x in Ioc a b, edgeCoeff e * speedE B e x := fun e =>
    setIntegral_nonneg measurableSet_Ioc fun x _ =>
      mul_nonneg (edgeCoeff_pos e).le (speedE_nonneg B e x)
  rw [lintegral_tsum fun e => ((hmeas e).const_mul _).ennreal_ofReal.aemeasurable]
  have h1 : ∀ e, ∫⁻ x in Ioc a b, ENNReal.ofReal (edgeCoeff e * speedE B e x) =
      ENNReal.ofReal (∫ x in Ioc a b, edgeCoeff e * speedE B e x) := fun e =>
    (ofReal_integral_eq_lintegral_ofReal (hI e) (Filter.Eventually.of_forall fun x =>
      mul_nonneg (edgeCoeff_pos e).le (speedE_nonneg B e x))).symm
  simp_rw [h1]
  have hid := h.variation_identity a b ha hab hb
  have h2 : ∀ e, ∫ x in Ioc a b, edgeCoeff e * speedE B e x =
      edgeCoeff e * ∫ r in a..b, |deriv (fun q => edgeValue (B q) e) r| := fun e => by
    rw [intervalIntegral.integral_of_le hab, integral_const_mul]
    rfl
  simp_rw [h2] at hnn ⊢
  have hsum : Summable fun e => edgeCoeff e * ∫ r in a..b, |deriv (fun q => edgeValue (B q) e) r| := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hid
    linarith
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ← hid]

theorem ae_speedSum_eq_one (h : VariationPath ω Ga Gb ℓ B τ σ Ba Bb)
    (hmeas : ∀ e, Measurable (speedE B e)) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 ℓ), ∑' e, ENNReal.ofReal (edgeCoeff e * speedE B e x) = 1 := by
  set M : ℝ → ℝ≥0∞ := fun x => ∑' e, ENNReal.ofReal (edgeCoeff e * speedE B e x) with hM
  have hMm : Measurable M :=
    Measurable.tsum fun e => ((hmeas e).const_mul _).ennreal_ofReal
  have hℓ : 0 < ℓ := h.length_pos
  have hcut : ∀ a b : ℝ, a < b →
      ((volume.restrict (Ioc 0 ℓ)).withDensity M) (Ioc a b) =
        volume.restrict (Ioc 0 ℓ) (Ioc a b) := by
    intro a b hab
    rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Measure.restrict_apply measurableSet_Ioc]
    have hset : Ioc a b ∩ Ioc 0 ℓ = Ioc (max a 0) (min b ℓ) := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, max_lt_iff, le_min_iff]
      tauto
    rw [hset]
    rcases le_or_gt (max a 0) (min b ℓ) with hle | hlt
    · rw [lintegral_speedSum h hmeas (le_max_right _ _) hle (min_le_right _ _), Real.volume_Ioc]
    · rw [Ioc_eq_empty (not_lt.2 hlt.le)]
      simp
  have hρ : (volume.restrict (Ioc 0 ℓ)).withDensity M = volume.restrict (Ioc 0 ℓ) := by
    have hfin : ∫⁻ x in Ioc 0 ℓ, M x = ENNReal.ofReal ℓ := by
      simpa using lintegral_speedSum h hmeas le_rfl hℓ.le le_rfl
    have : IsFiniteMeasure ((volume.restrict (Ioc 0 ℓ)).withDensity M) := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hfin]
      exact ENNReal.ofReal_lt_top
    refine Measure.ext_of_Ioc_finite _ _ ?_ fun a b hab => hcut a b hab
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hfin,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero]
  have hae := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := volume.restrict (Ioc 0 ℓ))
    hMm measurable_const (g := fun _ => (1 : ℝ≥0∞)) (fun s hs _ => by
      have h1 := congrArg (fun ρ : Measure ℝ => ρ s) hρ
      simp only [withDensity_apply _ hs] at h1
      rw [h1]
      simp)
  filter_upwards [hae] with x hx using hx

end AhlbergHoffman.A2.PartB.CornerFlux.Marked
