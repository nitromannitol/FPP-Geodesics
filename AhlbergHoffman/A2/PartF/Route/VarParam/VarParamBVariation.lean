/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.VarParamBChain
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.IntegralVariation
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# The weighted total variation of a family of cocycles

For a family `b` of cocycles with `c_e⁻¹`-Lipschitz edge
coordinates on `[0, L]`, the weighted variation `∑_e c_e Var_{[a, c]} b_·(e)` is additive over adjacent intervals and
equals `∫⁻_{(a, c]} ∑_e c_e |∂_t b_t(e)|` (Lipschitz functions are absolutely continuous and Tonelli). If moreover
the weighted `ℓ¹` estimate `∑_e c_e |b_t(e) - b_s(e)| ≤ |t - s|` holds, the weighted speed is at most `1` almost
everywhere, so the weighted variation over `[a, c]` is at most `c - a`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamAux

/-- The weighted total variation `∑_e c_e Var_{[a, c]} b_·(e)` of a family of cocycles. -/
noncomputable def wVar (b : ℝ → Cocycle) (a c : ℝ) : ℝ≥0∞ :=
  ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff e) * eVariationOn (fun r => edgeValue (b r) e) (Icc a c)

/-- Every edge coordinate is Lipschitz on `[0, L]`. -/
def LipFam (b : ℝ → Cocycle) (L : ℝ) : Prop :=
  ∀ e : EdgeIndex, ∃ C : ℝ≥0, LipschitzOnWith C (fun r => edgeValue (b r) e) (Icc 0 L)

theorem wVar_add (b : ℝ → Cocycle) {a m c : ℝ} (h1 : a ≤ m) (h2 : m ≤ c) :
    wVar b a m + wVar b m c = wVar b a c := by
  unfold wVar
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun e => ?_
  have := eVariationOn.Icc_add_Icc (fun r => edgeValue (b r) e) (s := univ) h1 h2 (mem_univ m)
  simp only [univ_inter] at this
  rw [← mul_add, this]

theorem ofReal_mul_variation_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {C : ℝ≥0}
    (hf : LipschitzOnWith C f (Icc a b)) {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal c * eVariationOn f (Icc a b) =
      ∫⁻ x in Ioc a b, ENNReal.ofReal (c * |deriv f x|) := by
  have hfu : LipschitzOnWith C f (uIcc a b) := by rwa [uIcc_of_le hab]
  have hdf := hfu.absolutelyContinuousOnInterval.intervalIntegrable_deriv
  have hint : IntegrableOn (fun x => c * |deriv f x|) (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hdf.abs.const_mul c)
  have h2 : c * ∫ x in a..b, |deriv f x| = ∫ x in Ioc a b, c * |deriv f x| := by
    rw [intervalIntegral.integral_of_le hab, integral_const_mul]
  rw [eVariationOn_eq_integral_abs_deriv hab hf, ← ENNReal.ofReal_mul hc, h2,
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => mul_nonneg hc (abs_nonneg _))]

theorem wVar_eq_lintegral {b : ℝ → Cocycle} {L : ℝ} (hlip : LipFam b L) {a c : ℝ} (ha : 0 ≤ a)
    (hac : a ≤ c) (hc : c ≤ L) :
    wVar b a c = ∫⁻ x in Ioc a c, ∑' e : EdgeIndex,
      ENNReal.ofReal (edgeCoeff e * |deriv (fun r => edgeValue (b r) e) x|) := by
  have hmeas : ∀ e : EdgeIndex, AEMeasurable (fun x : ℝ =>
      ENNReal.ofReal (edgeCoeff e * |deriv (fun r => edgeValue (b r) e) x|))
      (volume.restrict (Ioc a c)) := fun e =>
    ((continuous_abs.measurable.comp (measurable_deriv (fun r => edgeValue (b r) e))).const_mul
      (edgeCoeff e)).ennreal_ofReal.aemeasurable
  rw [lintegral_tsum hmeas]
  refine tsum_congr fun e => ?_
  obtain ⟨C, hC⟩ := hlip e
  exact ofReal_mul_variation_eq hac (hC.mono (Icc_subset_Icc ha hc)) (edgeCoeff_pos e).le

theorem ae_differentiableAt_edges {b : ℝ → Cocycle} {L : ℝ} (hlip : LipFam b L) :
    ∀ᵐ x : ℝ, x ∈ Ioo 0 L → ∀ e : EdgeIndex, DifferentiableAt ℝ (fun r => edgeValue (b r) e) x := by
  have h : ∀ e : EdgeIndex, ∀ᵐ x : ℝ, x ∈ Ioo 0 L →
      DifferentiableAt ℝ (fun r => edgeValue (b r) e) x := by
    intro e
    obtain ⟨C, hC⟩ := hlip e
    filter_upwards [hC.ae_differentiableWithinAt_of_mem] with x hx hxI
    exact (hx ⟨hxI.1.le, hxI.2.le⟩).differentiableAt (Icc_mem_nhds hxI.1 hxI.2)
  filter_upwards [ae_all_iff.2 h] with x hx hxI e using hx e hxI

theorem sum_edge_le_of_cocDist {b b' : Cocycle} {d : ℝ} (hd : 0 ≤ d)
    (h : cocDist b b' ≤ ENNReal.ofReal d) (F : Finset EdgeIndex) :
    ∑ e ∈ F, edgeCoeff e * |edgeValue b' e - edgeValue b e| ≤ d := by
  have hnn : ∀ e ∈ F, 0 ≤ edgeCoeff e * |edgeValue b' e - edgeValue b e| := fun e _ =>
    mul_nonneg (edgeCoeff_pos e).le (abs_nonneg _)
  have h1 : ENNReal.ofReal (∑ e ∈ F, edgeCoeff e * |edgeValue b' e - edgeValue b e|) ≤
      ENNReal.ofReal d := by
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    calc ∑ e ∈ F, ENNReal.ofReal (edgeCoeff e * |edgeValue b' e - edgeValue b e|)
        = ∑ e ∈ F, ENNReal.ofReal (edgeCoeff e) * ENNReal.ofReal |edgeValue b' e - edgeValue b e| :=
          Finset.sum_congr rfl fun e _ => ENNReal.ofReal_mul (edgeCoeff_pos e).le
      _ ≤ cocDist b b' := ENNReal.sum_le_tsum F
      _ ≤ ENNReal.ofReal d := h
  exact (ENNReal.ofReal_le_ofReal_iff hd).1 h1

theorem abs_edge_sub_le_of_cocDist {b b' : Cocycle} {d : ℝ} (hd : 0 ≤ d)
    (h : cocDist b b' ≤ ENNReal.ofReal d) (e : EdgeIndex) :
    |edgeValue b' e - edgeValue b e| ≤ (edgeCoeff e)⁻¹ * d := by
  have := sum_edge_le_of_cocDist hd h {e}
  rw [Finset.sum_singleton] at this
  rw [inv_mul_eq_div, le_div_iff₀ (edgeCoeff_pos e), mul_comm]
  exact this

theorem lipFam_of_cocDist {b : ℝ → Cocycle} {L : ℝ}
    (hw : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, cocDist (b s) (b t) ≤ ENNReal.ofReal |t - s|) :
    LipFam b L := by
  intro e
  have hc : 0 ≤ (edgeCoeff e)⁻¹ := inv_nonneg.2 (edgeCoeff_pos e).le
  refine ⟨(edgeCoeff e)⁻¹.toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hc, abs_sub_comm (edgeValue (b s) e), abs_sub_comm s t]
  exact abs_edge_sub_le_of_cocDist (abs_nonneg _) (hw s hs t ht) e

theorem ae_sum_speed_le_one {b : ℝ → Cocycle} {L : ℝ} (hlip : LipFam b L)
    (hw : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, cocDist (b s) (b t) ≤ ENNReal.ofReal |t - s|) :
    ∀ᵐ x : ℝ, x ∈ Ioo 0 L → ∑' e : EdgeIndex,
      ENNReal.ofReal (edgeCoeff e * |deriv (fun r => edgeValue (b r) e) x|) ≤ 1 := by
  filter_upwards [ae_differentiableAt_edges hlip] with x hx hxI
  refine ENNReal.summable.tsum_le_of_sum_le fun F => ?_
  have hnn : ∀ e ∈ F, 0 ≤ edgeCoeff e * |deriv (fun r => edgeValue (b r) e) x| := fun e _ =>
    mul_nonneg (edgeCoeff_pos e).le (abs_nonneg _)
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.ofReal_le_one]
  have ht : Tendsto (fun h : ℝ => ∑ e ∈ F, edgeCoeff e *
      |h⁻¹ • (edgeValue (b (x + h)) e - edgeValue (b x) e)|) (𝓝[>] 0)
      (𝓝 (∑ e ∈ F, edgeCoeff e * |deriv (fun r => edgeValue (b r) e) x|)) := by
    refine tendsto_finsetSum _ fun e _ => ?_
    exact ((((hx hxI e).hasDerivAt).tendsto_slope_zero_right).abs).const_mul _
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hxI.2 : 0 < L - x)] with h hh
  have hxI' : x ∈ Icc 0 L := ⟨hxI.1.le, hxI.2.le⟩
  have hxh : x + h ∈ Icc 0 L := ⟨by linarith [hxI.1, hh.1], by linarith [hh.2]⟩
  have hsum := sum_edge_le_of_cocDist (abs_nonneg _) (hw x hxI' (x + h) hxh) F
  have habs : |x + h - x| = h := by rw [add_sub_cancel_left, abs_of_pos hh.1]
  calc ∑ e ∈ F, edgeCoeff e * |h⁻¹ • (edgeValue (b (x + h)) e - edgeValue (b x) e)|
      = h⁻¹ * ∑ e ∈ F, edgeCoeff e * |edgeValue (b (x + h)) e - edgeValue (b x) e| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [smul_eq_mul, abs_mul, abs_inv, abs_of_pos hh.1]
        ring
    _ ≤ h⁻¹ * h := mul_le_mul_of_nonneg_left (hsum.trans habs.le) (inv_nonneg.2 hh.1.le)
    _ = 1 := inv_mul_cancel₀ hh.1.ne'

theorem wVar_le {b : ℝ → Cocycle} {L : ℝ}
    (hw : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, cocDist (b s) (b t) ≤ ENNReal.ofReal |t - s|) {a c : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ L) : wVar b a c ≤ ENNReal.ofReal (c - a) := by
  have hlip := lipFam_of_cocDist hw
  rw [wVar_eq_lintegral hlip ha hac hc]
  have hne : ∀ᵐ x : ℝ, x ≠ L := by simp [ae_iff, measure_singleton]
  calc ∫⁻ x in Ioc a c, ∑' e : EdgeIndex,
        ENNReal.ofReal (edgeCoeff e * |deriv (fun r => edgeValue (b r) e) x|)
      ≤ ∫⁻ _ in Ioc a c, 1 := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
        filter_upwards [ae_sum_speed_le_one hlip hw, hne] with x hx hxL hxI
        refine hx ⟨ha.trans_lt hxI.1, lt_of_le_of_ne (hxI.2.trans hc) hxL⟩
    _ = ENNReal.ofReal (c - a) := by simp [Real.volume_Ioc]

end VarParamAux

end AhlbergHoffman.A2.PartF
