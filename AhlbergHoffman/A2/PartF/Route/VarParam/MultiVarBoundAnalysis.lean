/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Profiles

/-!
# Absolute derivative integrals and affine filling

Analytic helpers for the integral of the marked derivative profile: the absolute
profile integral is coordinate variation, and affine filling adds no variation.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamAux

theorem marked_profile_lintegral_eq {ω : Config} {L : ℝ} {B : ℝ → Cocycle}
    (hL : 0 ≤ L) (hadd : ∀ t ∈ Icc 0 L, Additive (B t))
    (hedge : ∀ e u v, u ∈ Icc 0 L → v ∈ Icc 0 L →
      |edgeValue (B u) e - edgeValue (B v) e| ≤ (edgeCoeff e)⁻¹ * |u - v|)
    (x y : Vertex) :
    (∫⁻ t in Ioo 0 L, ENNReal.ofReal |Profile (fun _ r => B r) ω t y -
      Profile (fun _ r => B r) ω t x|) = eVariationOn (fun t => B t x y) (Icc 0 L) := by
  have hLip := fun a b => exists_lipschitzOnWith_coordinate hadd hedge a b
  obtain ⟨K, hK⟩ := hLip x y
  obtain ⟨Kx, hKx⟩ := hLip 0 x
  obtain ⟨Ky, hKy⟩ := hLip 0 y
  have hbx : BoundedVariationOn (fun t => B t 0 x) (uIcc 0 L) := by
    rw [uIcc_of_le hL]
    simpa only [inter_self] using hKx.locallyBoundedVariationOn 0 L ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩
  have hby : BoundedVariationOn (fun t => B t 0 y) (uIcc 0 L) := by
    rw [uIcc_of_le hL]
    simpa only [inter_self] using hKy.locallyBoundedVariationOn 0 L ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩
  have hae : ∀ᵐ t ∂volume, t ∈ Ioo 0 L →
      Profile (fun _ r => B r) ω t y - Profile (fun _ r => B r) ω t x =
        deriv (fun r => B r x y) t := by
    filter_upwards [hbx.ae_differentiableAt_of_mem_uIcc,
      hby.ae_differentiableAt_of_mem_uIcc] with t hx hy ht
    have htm : t ∈ uIcc 0 L := by
      rw [uIcc_of_le hL]
      exact ⟨ht.1.le, ht.2.le⟩
    have heq : (fun r => B r x y) =ᶠ[𝓝 t] fun r => B r 0 y - B r 0 x := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
      have ha := hadd r hr 0 x y
      linarith only [ha]
    rw [heq.deriv_eq]
    exact ((hy htm).hasDerivAt.sub (hx htm).hasDerivAt).deriv.symm
  have hKu : LipschitzOnWith K (fun t => B t x y) (uIcc 0 L) := by
    rwa [uIcc_of_le hL]
  have hdi := hKu.absolutelyContinuousOnInterval.intervalIntegrable_deriv.abs
  have hii := (intervalIntegrable_iff_integrableOn_Ioo_of_le hL).mp hdi
  have heq : (∫⁻ t in Ioo 0 L, ENNReal.ofReal |Profile (fun _ r => B r) ω t y -
      Profile (fun _ r => B r) ω t x|) =
      ∫⁻ t in Ioo 0 L, ENNReal.ofReal |deriv (fun r => B r x y) t| := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioo] with t ht htm
    rw [ht htm]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hii (Eventually.of_forall fun t => abs_nonneg _)]
  rw [eVariationOn_eq_integral_abs_deriv hL hK, intervalIntegral.integral_of_le hL]
  rw [integral_Ioc_eq_integral_Ioo]

/-- A continuous coordinate, affine off the closure of its selected values,
has no more variation than on those selected values. -/
theorem marked_affine_variation_le {s : Set ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hsub : closure s ⊆ Icc 0 L) (h0 : 0 ∈ closure s) (hL : L ∈ closure s)
    (hcont : ContinuousOn f (closure s)) (hbv : BoundedVariationOn f (closure s))
    (haff : ∀ l r, l ∈ closure s → r ∈ closure s → l < r →
      Ioo l r ⊆ Ioo 0 L \ closure s → ∀ t ∈ Icc l r,
      f t = (r - t) / (r - l) * f l + (t - l) / (r - l) * f r) :
    eVariationOn f (Icc 0 L) ≤ eVariationOn f s := by
  have heq : EqOn f (fillScalar (closure s) f 0 L) (Icc 0 L) := by
    intro t ht
    by_cases htK : t ∈ closure s
    · exact (fillScalar_eq_of_mem htK ht).symm
    obtain ⟨hlK, hrK, h0l, hlt, htr, hrL⟩ := parameterGap_bracket isClosed_closure h0 hL ht
    obtain ⟨hlt', htr', hopen⟩ := parameterGap_open isClosed_closure h0 hL ht htK
    have hlr := hlt'.trans htr'
    have hgap : Ioo (parameterGapLeft (closure s) t) (parameterGapRight (closure s) t) ⊆
        Ioo 0 L \ closure s := by
      intro u hu
      exact ⟨⟨h0l.trans_lt hu.1, hu.2.trans_le hrL⟩,
        fun huK => Set.notMem_empty u (hopen ▸ ⟨hu, huK⟩)⟩
    have ha := haff _ _ hlK hrK hlr hgap t ⟨hlt, htr⟩
    simpa only [fillScalar, fillCocycle, min_eq_left ht.2, max_eq_right ht.1,
      ite_eq_right hlr.ne, affineCocycle] using ha
  exact (eVariationOn.eq_of_eqOn heq).le.trans
    ((eVariationOn_fillScalar_le isClosed_closure h0 hL hsub hbv).trans
      (eVariationOn_closure_le hcont))

end VarParamAux
end AhlbergHoffman.A2.PartF
