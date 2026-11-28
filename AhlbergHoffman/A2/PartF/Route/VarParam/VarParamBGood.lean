/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.VarParamBVariation
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Speed
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Measurable
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The good times have full measure

The edge coordinates `r ↦ b_{ρ,r}(e)` are Lipschitz, so their
variation is the integral of the absolute derivative and they are differentiable almost everywhere (Rademacher). The
variation identity says that `∫⁻_{(a, c]} ∑_e c_e |∂ b(e)| = c - a`, so the weighted speed is `1` almost
everywhere (differentiation of the measure with density the speed). The shifted speeds `m_{ρ,z}` are bounded by
`2^{‖z‖₁}` there, hence locally integrable, and `r_{ρ,z} = ∫_0^· m_{ρ,z}` has derivative `m_{ρ,z}` almost everywhere
(Lebesgue differentiation). The conditions are countably many and are intersected.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamAux

theorem lipFam_of_edge_bound {b : ℝ → Cocycle} {L : ℝ}
    (h : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, ∀ e : EdgeIndex,
      |edgeValue (b s) e - edgeValue (b t) e| ≤ (edgeCoeff e)⁻¹ * |s - t|) : LipFam b L := by
  intro e
  have hc : 0 ≤ (edgeCoeff e)⁻¹ := inv_nonneg.2 (edgeCoeff_pos e).le
  refine ⟨(edgeCoeff e)⁻¹.toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hc]
  exact h s hs t ht e

/-- A measurable function whose integral over every `(a, c] ⊆ (0, L]` is the length is `1` almost everywhere. -/
theorem ae_eq_one_of_lintegral {M : ℝ → ℝ≥0∞} {L : ℝ} (hL : 0 < L) (hMm : Measurable M)
    (h : ∀ a c : ℝ, 0 ≤ a → a ≤ c → c ≤ L → ∫⁻ x in Ioc a c, M x = ENNReal.ofReal (c - a)) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 L), M x = 1 := by
  have hcut : ∀ a b : ℝ, a < b →
      ((volume.restrict (Ioc 0 L)).withDensity M) (Ioc a b) =
        volume.restrict (Ioc 0 L) (Ioc a b) := by
    intro a b hab
    rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Measure.restrict_apply measurableSet_Ioc]
    have hset : Ioc a b ∩ Ioc 0 L = Ioc (max a 0) (min b L) := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, max_lt_iff, le_min_iff]
      tauto
    rw [hset]
    rcases le_or_gt (max a 0) (min b L) with hle | hlt
    · rw [h _ _ (le_max_right _ _) hle (min_le_right _ _), Real.volume_Ioc]
    · rw [Ioc_eq_empty (not_lt.2 hlt.le)]
      simp
  have hρ : (volume.restrict (Ioc 0 L)).withDensity M = volume.restrict (Ioc 0 L) := by
    have hfin : ∫⁻ x in Ioc 0 L, M x = ENNReal.ofReal L := by
      simpa using h 0 L le_rfl hL.le le_rfl
    have : IsFiniteMeasure ((volume.restrict (Ioc 0 L)).withDensity M) := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hfin]
      exact ENNReal.ofReal_lt_top
    refine Measure.ext_of_Ioc_finite _ _ ?_ fun a b hab => hcut a b hab
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hfin,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero]
  have hae := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := volume.restrict (Ioc 0 L))
    hMm measurable_const (g := fun _ => (1 : ℝ≥0∞)) (fun s hs _ => by
      have h1 := congrArg (fun ρ : Measure ℝ => ρ s) hρ
      simp only [withDensity_apply _ hs] at h1
      rw [h1]
      simp)
  filter_upwards [hae] with x hx using hx

theorem ae_sum_speed_eq_one {b : ℝ → Cocycle} {L : ℝ} (hL : 0 < L) (hlip : LipFam b L)
    (hid : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ L → wVar b s t = ENNReal.ofReal (t - s)) :
    ∀ᵐ x : ℝ, x ∈ Ioo 0 L → (∀ e : EdgeIndex, DifferentiableAt ℝ (fun r => edgeValue (b r) e) x) ∧
      ∑' e : EdgeIndex, edgeCoeff e * |deriv (fun r => edgeValue (b r) e) x| = 1 := by
  have hMm : Measurable (fun x : ℝ => ∑' e : EdgeIndex,
      ENNReal.ofReal (edgeCoeff e * |deriv (fun r => edgeValue (b r) e) x|)) :=
    Measurable.tsum fun e =>
      ((continuous_abs.measurable.comp (measurable_deriv (fun r => edgeValue (b r) e))).const_mul
        (edgeCoeff e)).ennreal_ofReal
  have h1 := ae_eq_one_of_lintegral hL hMm fun a c ha hac hc => by
    rw [← wVar_eq_lintegral hlip ha hac hc]
    exact hid a c ha hac hc
  filter_upwards [ae_differentiableAt_edges hlip, (ae_restrict_iff' measurableSet_Ioc).1 h1]
    with x hd hx hxI
  refine ⟨hd hxI, ?_⟩
  have h2 : ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff e * |deriv (fun r => edgeValue (b r) e) x|) = 1 :=
    hx ⟨hxI.1, hxI.2.le⟩
  have h3 := Marked.tsum_toReal_nonneg
    (fun e : EdgeIndex => edgeCoeff e * |deriv (fun r => edgeValue (b r) e) x|)
    (fun e => mul_nonneg (edgeCoeff_pos e).le (abs_nonneg _))
  rw [h3, h2, ENNReal.toReal_one]

theorem shifted_speed_le {b : ℝ → Cocycle} {x : ℝ} (z : Vertex)
    (hsum : ∑' e : EdgeIndex, edgeCoeff e * |deriv (fun r => edgeValue (b r) e) x| = 1) :
    ∑' e : EdgeIndex, edgeCoeff (shiftEdge z e) * |deriv (fun r => edgeValue (b r) e) x| ≤
      Marked.shiftConst z := by
  have hs : Summable (fun e : EdgeIndex => edgeCoeff e * |deriv (fun r => edgeValue (b r) e) x|) := by
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn] at hsum
    exact zero_ne_one hsum
  have hle : ∀ e : EdgeIndex, edgeCoeff (shiftEdge z e) * |deriv (fun r => edgeValue (b r) e) x| ≤
      Marked.shiftConst z * (edgeCoeff e * |deriv (fun r => edgeValue (b r) e) x|) := by
    intro e
    calc edgeCoeff (shiftEdge z e) * |deriv (fun r => edgeValue (b r) e) x|
        ≤ (Marked.shiftConst z * edgeCoeff e) * |deriv (fun r => edgeValue (b r) e) x| :=
          mul_le_mul_of_nonneg_right (Marked.edgeCoeff_shift_le z e) (abs_nonneg _)
      _ = _ := by ring
  have hs2 := hs.mul_left (Marked.shiftConst z)
  have hs3 : Summable (fun e : EdgeIndex =>
      edgeCoeff (shiftEdge z e) * |deriv (fun r => edgeValue (b r) e) x|) :=
    Summable.of_nonneg_of_le (fun e => mul_nonneg (edgeCoeff_pos _).le (abs_nonneg _)) hle hs2
  calc ∑' e : EdgeIndex, edgeCoeff (shiftEdge z e) * |deriv (fun r => edgeValue (b r) e) x|
      ≤ ∑' e : EdgeIndex, Marked.shiftConst z * (edgeCoeff e * |deriv (fun r => edgeValue (b r) e) x|) :=
        hs3.tsum_le_tsum hle hs2
    _ = Marked.shiftConst z := by rw [tsum_mul_left, hsum, mul_one]

theorem ae_hasDerivAt_shifted {b : ℝ → Cocycle} {L : ℝ} (hL : 0 < L) (z : Vertex)
    (hgood : ∀ᵐ x : ℝ, x ∈ Ioo 0 L →
      (∀ e : EdgeIndex, DifferentiableAt ℝ (fun r => edgeValue (b r) e) x) ∧
        ∑' e : EdgeIndex, edgeCoeff e * |deriv (fun r => edgeValue (b r) e) x| = 1) :
    ∀ᵐ x : ℝ, x ∈ Ioo 0 L → HasDerivAt
      (fun r => ∫ s in (0 : ℝ)..r, ∑' e : EdgeIndex,
        edgeCoeff (shiftEdge z e) * |deriv (fun q => edgeValue (b q) e) s|)
      (∑' e : EdgeIndex, edgeCoeff (shiftEdge z e) * |deriv (fun q => edgeValue (b q) e) x|) x := by
  have hm : Measurable (fun s : ℝ => ∑' e : EdgeIndex,
      edgeCoeff (shiftEdge z e) * |deriv (fun q => edgeValue (b q) e) s|) :=
    Marked.measurable_tsum_nonneg (fun e =>
      (continuous_abs.measurable.comp (measurable_deriv (fun q => edgeValue (b q) e))).const_mul _)
      (fun e a => mul_nonneg (edgeCoeff_pos _).le (abs_nonneg _))
  have hne : ∀ᵐ x : ℝ, x ≠ L := by simp [ae_iff, measure_singleton]
  have hI : IntegrableOn (fun s : ℝ => ∑' e : EdgeIndex,
      edgeCoeff (shiftEdge z e) * |deriv (fun q => edgeValue (b q) e) s|) (Ioc 0 L) := by
    refine Measure.integrableOn_of_bounded (M := Marked.shiftConst z) (by simp)
      hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [hgood, hne] with x hx hxL hxI
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun e =>
      mul_nonneg (edgeCoeff_pos _).le (abs_nonneg _))]
    exact shifted_speed_le z (hx ⟨hxI.1, lt_of_le_of_ne hxI.2 hxL⟩).2
  have hII : IntervalIntegrable (fun s : ℝ => ∑' e : EdgeIndex,
      edgeCoeff (shiftEdge z e) * |deriv (fun q => edgeValue (b q) e) s|) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2 hI
  filter_upwards [hII.ae_hasDerivAt_integral] with x hx hxI
  exact hx (by rw [uIcc_of_le hL.le]; exact ⟨hxI.1.le, hxI.2.le⟩) 0 left_mem_uIcc

end VarParamAux

theorem Route.F714 (hF711 : Stmt.F711) (hF713 : Stmt.F713) : Stmt.F714 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  filter_upwards [hF711 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hF713 P hP hμ hQ hC hJ hO Ms Xint D hD] with ω h711 h713
  intro ρ hρ
  have hlip : VarParamAux.LipFam (D.b ω ρ) (D.L ω ρ) :=
    VarParamAux.lipFam_of_edge_bound fun s hs t ht e => (h711 ρ hρ t ht).2.2 s hs e
  refine ⟨?_, fun e s t hs hst ht => ?_⟩
  · by_cases hL : 0 < D.L ω ρ
    · have hid : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ D.L ω ρ →
          VarParamAux.wVar (D.b ω ρ) s t = ENNReal.ofReal (t - s) :=
        fun s t hs hst ht => (h713 ρ hρ s t hs hst ht).symm
      have hgood := VarParamAux.ae_sum_speed_eq_one hL hlip hid
      have hz := ae_all_iff.2 fun z : Vertex => VarParamAux.ae_hasDerivAt_shifted hL z hgood
      have hae : ∀ᵐ x : ℝ, x ∈ Ioo 0 (D.L ω ρ) → x ∈ D.goodTimes ω ρ := by
        filter_upwards [hgood, hz] with x hx hxz hxI
        exact ⟨hxI, (hx hxI).1, (hx hxI).2, fun z => hxz z hxI⟩
      have hnull : volume {x : ℝ | ¬ (x ∈ Ioo 0 (D.L ω ρ) → x ∈ D.goodTimes ω ρ)} = 0 :=
        ae_iff.1 hae
      have hsub : Ioo 0 (D.L ω ρ) \ D.goodTimes ω ρ ⊆
          {x : ℝ | ¬ (x ∈ Ioo 0 (D.L ω ρ) → x ∈ D.goodTimes ω ρ)} :=
        fun x hx h => hx.2 (h hx.1)
      exact measure_mono_null hsub hnull
    · rw [Ioo_eq_empty hL, empty_sdiff, measure_empty]
  · obtain ⟨C', hC'⟩ := hlip e
    exact eVariationOn_eq_integral_abs_deriv hst (hC'.mono (Icc_subset_Icc hs ht))

end AhlbergHoffman.A2.PartF
