/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovNodeVar
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovComb

/-! # The shifted variation parameter of a variation path

For a variation path, the shifted parameter `rParam` is the weighted sum of the integrals of
the absolute edge derivatives. It is continuous and monotone on the parameter interval, and
interpolates affinely on the gaps of the selected parameter set. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

theorem edgeCoeff_shiftEdge_le (z : Vertex) (e : EdgeIndex) :
    edgeCoeff (shiftEdge z e) ≤ (2 : ℝ) ^ (|z.1| + |z.2|) * edgeCoeff e := by
  unfold edgeCoeff shiftEdge
  rw [← zpow_add₀ two_ne_zero]
  apply zpow_le_zpow_right₀ (by norm_num)
  simp only [Prod.fst_sub, Prod.snd_sub]
  have h1 := abs_sub_abs_le_abs_sub e.1.1 z.1
  have h2 := abs_sub_abs_le_abs_sub e.1.2 z.2
  have h3 : |e.1.1 - z.1| = |e.1.1 - z.1| := rfl
  linarith

section Path

variable {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ} {B : Config → ℝ → Cocycle}
  {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}

/-- The edge derivative integral is a Lipschitz primitive. -/
theorem intervalIntegrable_abs_deriv_edge
    (hVP : VariationPath ω Ga Gb L (B ω) τ σ Ba Bb) (e : EdgeIndex) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    IntervalIntegrable (fun r => |deriv (fun p => edgeValue (B ω p) e) r|) volume a b := by
  have hfu : LipschitzOnWith ⟨(edgeCoeff e)⁻¹, inv_nonneg.mpr (edgeCoeff_pos e).le⟩
      (fun p => edgeValue (B ω p) e) (uIcc a b) :=
    (hVP.lipschitzOn_edge e).mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)
  exact hfu.absolutelyContinuousOnInterval.intervalIntegrable_deriv.abs

theorem integral_abs_deriv_edge_bounds
    (hVP : VariationPath ω Ga Gb L (B ω) τ σ Ba Bb) (e : EdgeIndex) {t : ℝ}
    (ht : t ∈ Icc 0 L) :
    0 ≤ ∫ r in (0 : ℝ)..t, |deriv (fun p => edgeValue (B ω p) e) r| ∧
      ∫ r in (0 : ℝ)..t, |deriv (fun p => edgeValue (B ω p) e) r| ≤
        4 * (passageTime ω e.1 (edgeHead e) : ℝ) := by
  refine ⟨intervalIntegral.integral_nonneg ht.1 (fun _ _ => abs_nonneg _), ?_⟩
  have hv := eVariationOn_eq_integral_abs_deriv ht.1
    ((hVP.lipschitzOn_edge e).mono (Icc_subset_Icc le_rfl ht.2))
  have h1 : eVariationOn (fun p => edgeValue (B ω p) e) (Icc 0 t) ≤
      ENNReal.ofReal (4 * (passageTime ω e.1 (edgeHead e) : ℝ)) :=
    (eVariationOn.mono _ (Icc_subset_Icc le_rfl ht.2)).trans
      (hVP.coordinate_variation e.1 (edgeHead e))
  rw [hv] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (NNReal.coe_nonneg _))).mp h1

theorem summable_shiftBound (hsum : Summable (fun e : EdgeIndex =>
      edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ))) (z : Vertex) :
    Summable (fun e : EdgeIndex => (2 : ℝ) ^ (|z.1| + |z.2|) * (4 *
      (edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)))) :=
  (hsum.mul_left 4).mul_left _

theorem shiftTerm_le (hVP : VariationPath ω Ga Gb L (B ω) τ σ Ba Bb) (z : Vertex)
    (e : EdgeIndex) {t : ℝ} (ht : t ∈ Icc 0 L) :
    edgeCoeff (shiftEdge z e) * ∫ r in (0 : ℝ)..t, |deriv (fun p => edgeValue (B ω p) e) r| ≤
      (2 : ℝ) ^ (|z.1| + |z.2|) * (4 * (edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ))) := by
  obtain ⟨h0, h1⟩ := integral_abs_deriv_edge_bounds hVP e ht
  have hc := edgeCoeff_shiftEdge_le z e
  have hp : (0 : ℝ) ≤ (passageTime ω e.1 (edgeHead e) : ℝ) := NNReal.coe_nonneg _
  calc _ ≤ ((2 : ℝ) ^ (|z.1| + |z.2|) * edgeCoeff e) * (4 * (passageTime ω e.1 (edgeHead e) : ℝ)) :=
        mul_le_mul hc h1 h0 (mul_nonneg (zpow_nonneg (by norm_num) _) (edgeCoeff_pos e).le)
    _ = _ := by ring

theorem summable_shiftTerm (hVP : VariationPath ω Ga Gb L (B ω) τ σ Ba Bb)
    (hsum : Summable (fun e : EdgeIndex => edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)))
    (z : Vertex) {t : ℝ} (ht : t ∈ Icc 0 L) :
    Summable (fun e : EdgeIndex => edgeCoeff (shiftEdge z e) *
      ∫ r in (0 : ℝ)..t, |deriv (fun p => edgeValue (B ω p) e) r|) :=
  (summable_shiftBound hsum z).of_nonneg_of_le
    (fun e => mul_nonneg (edgeCoeff_pos _).le (integral_abs_deriv_edge_bounds hVP e ht).1)
    (fun e => shiftTerm_le hVP z e ht)

/-- The shifted parameter is the weighted sum of the integrals of the edge derivatives. -/
theorem rParam_eq_tsum (hVP : VariationPath ω Ga Gb L (B ω) τ σ Ba Bb)
    (hsum : Summable (fun e : EdgeIndex => edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)))
    (z : Vertex) {t : ℝ} (ht : t ∈ Icc 0 L) :
    rParam (fun _ => L) B ω z t = ∑' e : EdgeIndex, edgeCoeff (shiftEdge z e) *
      ∫ r in (0 : ℝ)..t, |deriv (fun p => edgeValue (B ω p) e) r| := by
  unfold rParam mShift
  rw [intervalIntegral.integral_of_le ht.1]
  have hint (e : EdgeIndex) : Integrable (fun r => edgeCoeff (shiftEdge z e) *
      |deriv (fun p => edgeValue (B ω p) e) r|) (volume.restrict (Ioc 0 t)) := by
    have := (intervalIntegrable_abs_deriv_edge hVP e le_rfl ht.1 ht.2).const_mul
      (edgeCoeff (shiftEdge z e))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp this
  have hnorm (e : EdgeIndex) : ∫ r, ‖edgeCoeff (shiftEdge z e) *
      |deriv (fun p => edgeValue (B ω p) e) r|‖ ∂(volume.restrict (Ioc 0 t)) =
      edgeCoeff (shiftEdge z e) * ∫ r in (0 : ℝ)..t, |deriv (fun p => edgeValue (B ω p) e) r| := by
    rw [intervalIntegral.integral_of_le ht.1, ← integral_const_mul]
    congr 1
    funext r
    rw [Real.norm_of_nonneg (mul_nonneg (edgeCoeff_pos _).le (abs_nonneg _))]
  have hsm := summable_shiftTerm hVP hsum z ht
  have h := integral_tsum_of_summable_integral_norm hint (by simpa only [hnorm] using hsm)
  rw [← h]
  apply tsum_congr
  intro e
  rw [integral_const_mul, intervalIntegral.integral_of_le ht.1]

theorem monotoneOn_rParam (hVP : VariationPath ω Ga Gb L (B ω) τ σ Ba Bb)
    (hsum : Summable (fun e : EdgeIndex => edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)))
    (z : Vertex) : MonotoneOn (rParam (fun _ => L) B ω z) (Icc 0 L) := by
  intro s hs t ht hst
  rw [rParam_eq_tsum hVP hsum z hs, rParam_eq_tsum hVP hsum z ht]
  apply (summable_shiftTerm hVP hsum z hs).tsum_le_tsum _ (summable_shiftTerm hVP hsum z ht)
  intro e
  apply mul_le_mul_of_nonneg_left _ (edgeCoeff_pos _).le
  exact intervalIntegral.integral_mono_interval le_rfl hs.1 hst
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (intervalIntegrable_abs_deriv_edge hVP e le_rfl ht.1 ht.2)

theorem continuousOn_rParam (hVP : VariationPath ω Ga Gb L (B ω) τ σ Ba Bb)
    (hsum : Summable (fun e : EdgeIndex => edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)))
    (z : Vertex) : ContinuousOn (rParam (fun _ => L) B ω z) (Icc 0 L) := by
  have hL : (0 : ℝ) ≤ L := hVP.length_pos.le
  have hc : ContinuousOn (fun t => ∑' e : EdgeIndex, edgeCoeff (shiftEdge z e) *
      ∫ r in (0 : ℝ)..t, |deriv (fun p => edgeValue (B ω p) e) r|) (Icc 0 L) := by
    refine continuousOn_tsum (u := fun e : EdgeIndex => (2 : ℝ) ^ (|z.1| + |z.2|) * (4 *
      (edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)))) (fun e => ?_)
      (summable_shiftBound hsum z) (fun e t ht => ?_)
    · apply ContinuousOn.mul continuousOn_const
      have := intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_abs_deriv_edge hVP e le_rfl hL le_rfl) (a := 0)
        (by rw [uIcc_of_le hL]; exact ⟨le_rfl, hL⟩)
      rwa [uIcc_of_le hL] at this
    · rw [Real.norm_of_nonneg (mul_nonneg (edgeCoeff_pos _).le
        (integral_abs_deriv_edge_bounds hVP e ht).1)]
      exact shiftTerm_le hVP z e ht
  exact hc.congr (fun t ht => rParam_eq_tsum hVP hsum z ht)

/-- On a point where the coordinate is affine the absolute derivative integral is affine. -/
theorem integral_abs_deriv_affine {f : ℝ → ℝ} {s u : ℝ} (hsu : s < u)
    (haff : ∀ r ∈ Icc s u, f r = ((u - r) / (u - s)) * f s + ((r - s) / (u - s)) * f u)
    {r : ℝ} (hr : r ∈ Icc s u) :
    ∫ x in s..r, |deriv f x| = ((r - s) / (u - s)) * |f u - f s| := by
  have hd : ∀ x ∈ Ioo s u, deriv f x = (f u - f s) / (u - s) := by
    intro x hx
    have hne : u - s ≠ 0 := (sub_pos.mpr hsu).ne'
    have hg : ∀ p, ((u - p) / (u - s)) * f s + ((p - s) / (u - s)) * f u =
        (u * f s - s * f u) / (u - s) + ((f u - f s) / (u - s)) * p := by
      intro p
      field_simp
      ring
    have hev : f =ᶠ[𝓝 x] fun p => (u * f s - s * f u) / (u - s) + ((f u - f s) / (u - s)) * p := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with p hp
      rw [haff p ⟨hp.1.le, hp.2.le⟩, hg]
    rw [hev.deriv_eq]
    have := ((hasDerivAt_id x).const_mul ((f u - f s) / (u - s))).const_add
      ((u * f s - s * f u) / (u - s))
    simpa only [id, mul_one] using this.deriv
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc s r → |deriv f x| = |(f u - f s) / (u - s)| := by
    filter_upwards [(Set.countable_singleton u).ae_notMem (volume : Measure ℝ)] with x hx hxm
    rw [uIoc_of_le hr.1] at hxm
    have hxu : x < u := lt_of_le_of_ne (hxm.2.trans hr.2) (fun h => hx (by simp [h]))
    rw [hd x ⟨hxm.1, hxu⟩]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  rw [abs_div, abs_of_pos (sub_pos.mpr hsu)]
  field_simp

/-- On a gap of the selected parameters the shifted parameter is affine. -/
theorem rParam_gap (hVP : VariationPath ω Ga Gb L (B ω) τ σ Ba Bb)
    (hsum : Summable (fun e : EdgeIndex => edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)))
    (z : Vertex) {s u : ℝ} (hs : s ∈ closure (range τ)) (hu : u ∈ closure (range τ)) (hsu : s < u)
    (hgap : Ioo s u ∩ closure (range τ) = ∅) {r : ℝ} (hr : r ∈ Icc s u) :
    rParam (fun _ => L) B ω z r = ((u - r) / (u - s)) * rParam (fun _ => L) B ω z s +
      ((r - s) / (u - s)) * rParam (fun _ => L) B ω z u := by
  have hsI : s ∈ Icc 0 L := hVP.params_bounded hs
  have huI : u ∈ Icc 0 L := hVP.params_bounded hu
  have hrI : r ∈ Icc 0 L := ⟨hsI.1.trans hr.1, hr.2.trans huI.2⟩
  rw [rParam_eq_tsum hVP hsum z hsI, rParam_eq_tsum hVP hsum z huI,
    rParam_eq_tsum hVP hsum z hrI]
  have hne : u - s ≠ 0 := (sub_pos.mpr hsu).ne'
  have hJ (e : EdgeIndex) :
      (∫ x in (0 : ℝ)..r, |deriv (fun p => edgeValue (B ω p) e) x|) =
        ((u - r) / (u - s)) * (∫ x in (0 : ℝ)..s, |deriv (fun p => edgeValue (B ω p) e) x|) +
        ((r - s) / (u - s)) * (∫ x in (0 : ℝ)..u, |deriv (fun p => edgeValue (B ω p) e) x|) := by
    have haff : ∀ p ∈ Icc s u, edgeValue (B ω p) e =
        ((u - p) / (u - s)) * edgeValue (B ω s) e + ((p - s) / (u - s)) * edgeValue (B ω u) e :=
      fun p hp => hVP.affine_on_parameter_gaps s u hs hu hsu hgap p hp e.1 (edgeHead e)
    have hi (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :=
      intervalIntegrable_abs_deriv_edge hVP e ha hab hb
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hi 0 s le_rfl hsI.1 hsI.2) (hi s r hsI.1 hr.1 hrI.2)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hi 0 s le_rfl hsI.1 hsI.2) (hi s u hsI.1 hsu.le huI.2)
    have h3 := integral_abs_deriv_affine hsu haff hr
    have h4 := integral_abs_deriv_affine hsu haff (⟨hsu.le, le_rfl⟩ : u ∈ Icc s u)
    rw [div_self hne, one_mul] at h4
    rw [← h1, h3, ← h2, h4]
    field_simp
    ring
  have s1 := summable_shiftTerm hVP hsum z hsI
  have s2 := summable_shiftTerm hVP hsum z huI
  have e1 : (fun e : EdgeIndex => edgeCoeff (shiftEdge z e) *
      ∫ x in (0 : ℝ)..r, |deriv (fun p => edgeValue (B ω p) e) x|) =
      fun e => ((u - r) / (u - s)) * (edgeCoeff (shiftEdge z e) *
        ∫ x in (0 : ℝ)..s, |deriv (fun p => edgeValue (B ω p) e) x|) +
      ((r - s) / (u - s)) * (edgeCoeff (shiftEdge z e) *
        ∫ x in (0 : ℝ)..u, |deriv (fun p => edgeValue (B ω p) e) x|) := by
    funext e
    rw [hJ e]
    ring
  rw [e1, Summable.tsum_add (s1.mul_left _) (s2.mul_left _), tsum_mul_left, tsum_mul_left]

end Path

end AhlbergHoffman.A2.PartB.CornerFlux
