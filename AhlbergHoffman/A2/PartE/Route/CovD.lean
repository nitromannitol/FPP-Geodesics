/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.CovK
public import AhlbergHoffman.A2.PartE.Route.CrossOrbit
public import AhlbergHoffman.A2.PartB.CornerFlux.Current

/-!
# Covariance of the good times `𝒟(ω)`

This is part of the covariance clause of the parametrization lemma, from the specification `IsVarParam` as stated.

* `covD_inverse`: `r_{-z}^{θ_z ω}` and `r_z^ω` are inverse bijections between `(0, 𝔏(ω))` and `(0, 𝔏(θ_z ω))`.
* `covD_comp`: `r_w^{θ_z ω} ∘ r_z^ω = r_{z+w}^ω` on `(0, 𝔏(ω))`.
* `covD_image_eq`: `r_z(𝒟(ω)) = 𝒟(θ_z ω)` (inverse function rule and chain rule at a good time).
* `covD_ae_goodTimes_covariant_forall`: almost surely for every `z` (hypothesis `hgood` of `exists_isContourEvent_route_of_cov`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
open AhlbergHoffman AhlbergHoffman.A2

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux

/-! ### U8: `r_{-z}^{θ_z ω}` inverts `r_z^ω` on the open intervals; the composition law -/

theorem covD_inverse {ω : Config} {z : Vertex} {Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => D.b p.1 r x y) p.2))
    (hE : CovPathEnv Ga Gb D ω) (hE' : CovPathEnv Ga Gb D (latticeShift z ω)) :
    (∀ t ∈ Ioo 0 (D.L ω),
        rParam D.L D.b (latticeShift z ω) (-z) (rParam D.L D.b ω z t) = t) ∧
      (∀ u ∈ Ioo 0 (D.L (latticeShift z ω)),
        rParam D.L D.b ω z (rParam D.L D.b (latticeShift z ω) (-z) u) = u) ∧
      (∀ u ∈ Ioo 0 (D.L (latticeShift z ω)),
        rParam D.L D.b (latticeShift z ω) (-z) u ∈ Ioo 0 (D.L ω)) ∧
      ∀ t ∈ Ioo 0 (D.L ω), rParam D.L D.b ω z t ∈ Ioo 0 (D.L (latticeShift z ω)) := by
  have hback : latticeShift (-z) (latticeShift z ω) = ω := by
    rw [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero]
  obtain ⟨hc, hlen, himg⟩ := hE.shift z
  obtain ⟨hc', hlen', himg'⟩ := hE'.shift (-z)
  have hV : CovVarPath Ga Gb D ω := hE.path
  have hV' : CovVarPath Ga Gb D (latticeShift z ω) := hE'.path
  have hV'' : CovVarPath Ga Gb D (latticeShift (-z) (latticeShift z ω)) := by
    rw [hback]
    exact hV
  have h4 := Cur.ae_mShift_mul (L := D.L) (B := D.b) (τ := D.τ) (σ := D.σ)
    (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω)) hd hV hV' hc hlen himg
  have h4' := Cur.ae_mShift_mul (L := D.L) (B := D.b) (τ := D.τ) (σ := D.σ)
    (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω)) hd hV' hV'' hc' hlen' himg'
  refine ⟨fun t ht => Cur.rParam_rParam (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω))
    hd hV hV' hlen himg h4 ht, fun u hu => ?_, fun u hu => ?_,
    fun t ht => Cur.rParam_mem_Ioo (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω))
      hd hV hlen ht⟩
  · have h := Cur.rParam_rParam (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω))
      hd hV' hV'' hlen' himg' h4' hu
    rw [neg_neg, hback] at h
    exact h
  · have h := Cur.rParam_mem_Ioo (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω))
      hd hV' hlen' hu
    rw [hback] at h
    exact h

theorem covD_comp {ω : Config} {z : Vertex} {Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => D.b p.1 r x y) p.2))
    (hE : CovPathEnv Ga Gb D ω) (hE' : CovPathEnv Ga Gb D (latticeShift z ω)) (w : Vertex) {t : ℝ}
    (ht : t ∈ Ioo 0 (D.L ω)) :
    rParam D.L D.b (latticeShift z ω) w (rParam D.L D.b ω z t) = rParam D.L D.b ω (z + w) t := by
  obtain ⟨hc, hlen, himg⟩ := hE.shift z
  have hV : CovVarPath Ga Gb D ω := hE.path
  have hV' : CovVarPath Ga Gb D (latticeShift z ω) := hE'.path
  exact crossOrbit_rParam_comp_aux (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω))
    hd w hV hV' hlen himg
    (crossOrbit_ae_mShift_comp (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω))
      hd w hV hV' hc hlen himg) ht

/-! ### U9: the image of a good time is a good time -/

/-- At a good time the shifted speed is at least `2^{-‖z‖₁}`. -/
theorem covD_mShift_pos {ω : Config} {D : VarData} {t : ℝ} (ht : t ∈ D.goodTimes ω)
    (z : Vertex) : 0 < mShift D.b ω z t := by
  obtain ⟨-, -, hsum, -⟩ := ht
  have hs : Summable fun e : EdgeIndex =>
      edgeCoeff e * |deriv (fun r => edgeValue (D.b ω r) e) t| := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hsum
    exact zero_ne_one hsum
  have hK : 0 < (2 : ℝ) ^ (|z.1| + |z.2|) := zpow_pos (by norm_num) _
  have hup : ∀ e : EdgeIndex, edgeCoeff (shiftEdge z e) *
      |deriv (fun r => edgeValue (D.b ω r) e) t| ≤
      (2 : ℝ) ^ (|z.1| + |z.2|) * (edgeCoeff e * |deriv (fun r => edgeValue (D.b ω r) e) t|) := by
    intro e
    have := mul_le_mul_of_nonneg_right (edgeCoeff_shiftEdge_le z e)
      (abs_nonneg (deriv (fun r => edgeValue (D.b ω r) e) t))
    simpa only [mul_assoc] using this
  have hs' : Summable fun e : EdgeIndex => edgeCoeff (shiftEdge z e) *
      |deriv (fun r => edgeValue (D.b ω r) e) t| :=
    (hs.mul_left _).of_nonneg_of_le (fun e => mul_nonneg (edgeCoeff_pos _).le (abs_nonneg _)) hup
  have hlow : ∀ e : EdgeIndex, ((2 : ℝ) ^ (|z.1| + |z.2|))⁻¹ *
      (edgeCoeff e * |deriv (fun r => edgeValue (D.b ω r) e) t|) ≤
      edgeCoeff (shiftEdge z e) * |deriv (fun r => edgeValue (D.b ω r) e) t| := by
    intro e
    have h2 : ((2 : ℝ) ^ (|z.1| + |z.2|))⁻¹ * edgeCoeff e ≤ edgeCoeff (shiftEdge z e) := by
      rw [inv_mul_le_iff₀ hK]
      exact covK_edgeCoeff_le_shift z e
    calc ((2 : ℝ) ^ (|z.1| + |z.2|))⁻¹ *
          (edgeCoeff e * |deriv (fun r => edgeValue (D.b ω r) e) t|) =
          (((2 : ℝ) ^ (|z.1| + |z.2|))⁻¹ * edgeCoeff e) *
            |deriv (fun r => edgeValue (D.b ω r) e) t| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have h := (hs.mul_left ((2 : ℝ) ^ (|z.1| + |z.2|))⁻¹).tsum_le_tsum hlow hs'
  rw [tsum_mul_left, hsum, mul_one] at h
  exact lt_of_lt_of_le (inv_pos.mpr hK) h

theorem covD_image_subset {ω : Config} {z : Vertex} {Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => D.b p.1 r x y) p.2))
    (hE : CovPathEnv Ga Gb D ω) (hE' : CovPathEnv Ga Gb D (latticeShift z ω)) :
    rParam D.L D.b ω z '' D.goodTimes ω ⊆ D.goodTimes (latticeShift z ω) := by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨hinv1, hinv2, hinv3, hinv4⟩ := covD_inverse hd hE hE'
  have hmpos : 0 < mShift D.b ω z t := covD_mShift_pos ht z
  obtain ⟨htI, hdiff, -, hderiv⟩ := ht
  have huI := hinv4 t htI
  have hgu : rParam D.L D.b (latticeShift z ω) (-z) (rParam D.L D.b ω z t) = t := hinv1 t htI
  have hnhds : Ioo 0 (D.L (latticeShift z ω)) ∈ 𝓝 (rParam D.L D.b ω z t) :=
    isOpen_Ioo.mem_nhds huI
  -- the inverse `g = r_{-z}^{θ_z ω}` is continuous at `u = r_z(t)` and has derivative `1 / m_z(t)`
  have hgc : ContinuousAt (rParam D.L D.b (latticeShift z ω) (-z)) (rParam D.L D.b ω z t) :=
    ((nearestParams_continuousOn_rParam (Lf := D.L) (B := D.b) hE'.path (-z)).mono
      Ioo_subset_Icc_self).continuousAt hnhds
  have hgd : HasDerivAt (rParam D.L D.b (latticeShift z ω) (-z)) (mShift D.b ω z t)⁻¹
      (rParam D.L D.b ω z t) := by
    refine HasDerivAt.of_local_left_inverse hgc ?_ hmpos.ne'
      (Filter.mem_of_superset hnhds fun y hy => hinv2 y hy)
    rw [hgu]
    exact hderiv z
  -- near `u`, the coordinates of `θ_z ω` are those of `ω` read through `g`
  have hloc : ∀ e' : EdgeIndex,
      (fun r => edgeValue (D.b (latticeShift z ω) r) e') =ᶠ[𝓝 (rParam D.L D.b ω z t)]
        (fun r => edgeValue (D.b ω r) (edgeAdd z e')) ∘
          rParam D.L D.b (latticeShift z ω) (-z) := by
    intro e'
    filter_upwards [hnhds] with y hy
    have hgy : rParam D.L D.b (latticeShift z ω) (-z) y ∈ Icc 0 (D.L ω) :=
      Ioo_subset_Icc_self (hinv3 y hy)
    have hc := (hE.shift z).1 _ hgy
    rw [hinv2 y hy] at hc
    have hcoc : D.b (latticeShift z ω) y =
        shiftCocycle z (D.b ω (rParam D.L D.b (latticeShift z ω) (-z) y)) := by
      funext x x'
      exact hc x x'
    simp only [Function.comp_apply, hcoc, edgeValue_shiftCocycle]
  have hder : ∀ e' : EdgeIndex, HasDerivAt (fun r => edgeValue (D.b (latticeShift z ω) r) e')
      (deriv (fun r => edgeValue (D.b ω r) (edgeAdd z e')) t * (mShift D.b ω z t)⁻¹)
      (rParam D.L D.b ω z t) := by
    intro e'
    have h1 : HasDerivAt (fun r => edgeValue (D.b ω r) (edgeAdd z e'))
        (deriv (fun r => edgeValue (D.b ω r) (edgeAdd z e')) t)
        (rParam D.L D.b (latticeShift z ω) (-z) (rParam D.L D.b ω z t)) := by
      rw [hgu]
      exact (hdiff (edgeAdd z e')).hasDerivAt
    exact (h1.comp _ hgd).congr_of_eventuallyEq (hloc e')
  -- the shifted speeds of `θ_z ω` at `u`
  have hm' : ∀ w : Vertex, mShift D.b (latticeShift z ω) w (rParam D.L D.b ω z t) =
      mShift D.b ω (z + w) t * (mShift D.b ω z t)⁻¹ := by
    intro w
    have hs : ∀ e' : EdgeIndex, shiftEdge (z + w) (edgeAdd z e') = shiftEdge w e' := by
      intro e'
      simp only [shiftEdge, edgeAdd, Prod.mk.injEq, and_true]
      abel
    have hre : ∑' e' : EdgeIndex, edgeCoeff (shiftEdge (z + w) (edgeAdd z e')) *
        |deriv (fun r => edgeValue (D.b ω r) (edgeAdd z e')) t| = mShift D.b ω (z + w) t :=
      tsum_edgeAdd z (fun e => edgeCoeff (shiftEdge (z + w) e) *
        |deriv (fun r => edgeValue (D.b ω r) e) t|)
    have hterm : ∀ e' : EdgeIndex, edgeCoeff (shiftEdge w e') *
        |deriv (fun r => edgeValue (D.b (latticeShift z ω) r) e') (rParam D.L D.b ω z t)| =
        edgeCoeff (shiftEdge (z + w) (edgeAdd z e')) *
          |deriv (fun r => edgeValue (D.b ω r) (edgeAdd z e')) t| * (mShift D.b ω z t)⁻¹ := by
      intro e'
      rw [(hder e').deriv, abs_mul, abs_inv, abs_of_pos hmpos, hs e']
      ring
    change ∑' e' : EdgeIndex, edgeCoeff (shiftEdge w e') *
        |deriv (fun r => edgeValue (D.b (latticeShift z ω) r) e') (rParam D.L D.b ω z t)| = _
    rw [tsum_congr hterm, tsum_mul_right, hre]
  have hsum' : ∑' e' : EdgeIndex, edgeCoeff e' *
      |deriv (fun r => edgeValue (D.b (latticeShift z ω) r) e') (rParam D.L D.b ω z t)| = 1 := by
    have h0 := hm' 0
    rw [add_zero, mul_inv_cancel₀ hmpos.ne'] at h0
    have hc : ∀ e : EdgeIndex, shiftEdge 0 e = e := fun e => by
      simp only [shiftEdge, sub_zero]
    simpa only [mShift, hc] using h0
  have hrw : ∀ w : Vertex, HasDerivAt (fun r => rParam D.L D.b (latticeShift z ω) w r)
      (mShift D.b (latticeShift z ω) w (rParam D.L D.b ω z t)) (rParam D.L D.b ω z t) := by
    intro w
    have hloc' : (fun r => rParam D.L D.b (latticeShift z ω) w r) =ᶠ[𝓝 (rParam D.L D.b ω z t)]
        (fun r => rParam D.L D.b ω (z + w) r) ∘ rParam D.L D.b (latticeShift z ω) (-z) := by
      filter_upwards [hnhds] with y hy
      have h := covD_comp hd hE hE' w (hinv3 y hy)
      rw [hinv2 y hy] at h
      exact h
    have h1 : HasDerivAt (fun r => rParam D.L D.b ω (z + w) r) (mShift D.b ω (z + w) t)
        (rParam D.L D.b (latticeShift z ω) (-z) (rParam D.L D.b ω z t)) := by
      rw [hgu]
      exact hderiv (z + w)
    rw [hm' w]
    exact (h1.comp _ hgd).congr_of_eventuallyEq hloc'
  exact ⟨huI, fun e' => (hder e').differentiableAt, hsum', hrw⟩

/-! ### Equality -/

theorem covD_image_eq {ω : Config} {z : Vertex} {Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => D.b p.1 r x y) p.2))
    (hE : CovPathEnv Ga Gb D ω) (hE' : CovPathEnv Ga Gb D (latticeShift z ω)) :
    rParam D.L D.b ω z '' D.goodTimes ω = D.goodTimes (latticeShift z ω) := by
  refine Subset.antisymm (covD_image_subset hd hE hE') ?_
  intro u hu
  have hback : latticeShift (-z) (latticeShift z ω) = ω := by
    rw [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero]
  have hE'' : CovPathEnv Ga Gb D (latticeShift (-z) (latticeShift z ω)) := by
    rw [hback]
    exact hE
  have h := covD_image_subset hd hE' hE'' ⟨u, hu, rfl⟩
  rw [hback] at h
  exact ⟨_, h, (covD_inverse hd hE hE').2.1 u hu.1⟩

/-! ### Covariance of `𝒟` -/

/-- `𝒟`-covariance (`hgood` of `exists_isContourEvent_route_of_cov`). -/
theorem covD_ae_goodTimes_covariant_forall {P : Measure Config} (hP : IsTranslationInvariant P)
    {Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ω ∂P, ∀ z : Vertex,
      rParam D.L D.b ω z '' D.goodTimes ω = D.goodTimes (latticeShift z ω) := by
  filter_upwards [covK_ae_pathEnv_shifts hP hD] with ω h z
  have hE : CovPathEnv Ga Gb D ω := by
    have h0 := h 0
    rw [latticeShift_zero] at h0
    exact h0
  exact covD_image_eq hD.family.deriv_measurable hE (h z)

end AhlbergHoffman.A2.PartE
