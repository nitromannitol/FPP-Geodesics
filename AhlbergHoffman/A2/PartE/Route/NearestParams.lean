/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovRho
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.SelectedBusemann

/-!
# The nearest parameters `t^∓` of the variation parametrization

* `tLower_tUpper_mem_nodes_route`: on `Ω` and for a good time `t`, `t^∓ ∈ K(ω) ∩ (0, 𝔏(ω))` and
  `t^- ≤ t ≤ t^+`.
* `tLower_tUpper_covariant_route_of_nodes`: `r_z(t^±(ω)) = (r_z(t))^±(θ_z ω)`, from the two covariance clauses
  of the parametrization lemma that the specification `IsVarParam` does not carry: `r_z` is strictly increasing on `[0, 𝔏(ω)]` and
  `r_z(K(ω)) = K(θ_z ω)`.
* `nearestParams_rParam_sub_bounds`, `nearestParams_strictMonoOn_rParam`, `nearestParams_continuousOn_rParam`: the
  clause "`r_z` increasing, bi-Lipschitz" is a consequence of the variation identity
  (`2^{-‖z‖₁} (t - s) ≤ r_z(t) - r_z(s) ≤ 2^{‖z‖₁} (t - s)`), so only the node clause remains
  (`tLower_tUpper_covariant_route_of_image`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Nodes

variable {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {ω : Config}

/-- The parameter set `K(ω)` lies in `[0, 𝔏(ω)]` for a variation path. -/
theorem nearestParams_nodes_subset_Icc
    (hV : VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω))) :
    D.nodes ω ⊆ Icc 0 (D.L ω) := by
  refine closure_minimal ?_ isClosed_Icc
  rintro y (rfl | rfl | ⟨n, rfl⟩)
  · exact ⟨le_rfl, hV.length_pos.le⟩
  · exact ⟨hV.length_pos.le, le_rfl⟩
  · exact hV.params_bounded (subset_closure ⟨n, rfl⟩)

end Nodes

/-- For `ω ∈ Ω_**` and a good time `t ∈ 𝒟(ω)` the nearest parameters `t^∓(ω)`
of `K(ω)` are points of `K(ω) ∩ (0, 𝔏(ω))` with `t^-(ω) ≤ t ≤ t^+(ω)` (`tLower_tUpper_mem_nodes`). -/
theorem tLower_tUpper_mem_nodes_route {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ω : Config} (hω : ω ∈ Ω)
    {t : ℝ} (ht : t ∈ D.goodTimes ω) :
    (D.tLower ω t (Ioo_subset_Icc_self ht.1) ∈ D.nodes ω ∩ Ioo 0 (D.L ω) ∧
        D.tLower ω t (Ioo_subset_Icc_self ht.1) ≤ t) ∧
      (D.tUpper ω t (Ioo_subset_Icc_self ht.1) ∈ D.nodes ω ∩ Ioo 0 (D.L ω) ∧
        t ≤ D.tUpper ω t (Ioo_subset_Icc_self ht.1)) := by
  have hV := hΩ.path ω hω
  have ht1 : t ∈ Ioo 0 (D.L ω) := ht.1
  have hti : t ∈ Icc 0 (D.L ω) := Ioo_subset_Icc_self ht1
  obtain ⟨hlow, hlow_le⟩ := D.tLower_mem ω hti
  obtain ⟨hup, hup_ge⟩ := D.tUpper_mem ω hti
  refine ⟨⟨⟨hlow, ?_, ?_⟩, hlow_le.2⟩, ⟨hup, ?_, ?_⟩, hup_ge.1⟩
  · obtain ⟨n, hn⟩ := hV.exists_selected_lt ht1.1
    have hn' := (hV.selected_interior n).1
    exact lt_of_lt_of_le hn'.1
      (D.le_tLower ω hti ⟨D.τ_mem_nodes ω n, hn'.1.le, hn.le⟩)
  · exact lt_of_le_of_lt hlow_le.2 ht1.2
  · exact lt_of_lt_of_le ht1.1 hup_ge.1
  · obtain ⟨n, hn⟩ := hV.exists_lt_selected ht1.2
    have hn' := (hV.selected_interior n).1
    exact lt_of_le_of_lt (D.tUpper_le ω hti ⟨D.τ_mem_nodes ω n, hn.le, hn'.2.le⟩) hn'.2

/-- Covariance of the nearest parameters (`tLower_tUpper_covariant`), from the two covariance clauses of the parametrization lemma that `IsVarParam` does not carry: if
`r_z` is strictly increasing on `[0, 𝔏(ω)]` and maps `K(ω)` onto `K(θ_z ω)`, then
`r_z(t^±(ω)) = (r_z(t))^±(θ_z ω)` for `ω ∈ Ω_**` and a good time `t`. -/
theorem tLower_tUpper_covariant_route_of_nodes {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ω : Config}
    (hω : ω ∈ Ω) {t : ℝ} (ht : t ∈ D.goodTimes ω) (z : Vertex)
    (hstrict : StrictMonoOn (rParam D.L D.b ω z) (Icc 0 (D.L ω)))
    (himage : rParam D.L D.b ω z '' D.nodes ω = D.nodes (latticeShift z ω))
    (ht' : rParam D.L D.b ω z t ∈ Icc 0 (D.L (latticeShift z ω))) :
    rParam D.L D.b ω z (D.tLower ω t (Ioo_subset_Icc_self ht.1)) =
        D.tLower (latticeShift z ω) (rParam D.L D.b ω z t) ht' ∧
      rParam D.L D.b ω z (D.tUpper ω t (Ioo_subset_Icc_self ht.1)) =
        D.tUpper (latticeShift z ω) (rParam D.L D.b ω z t) ht' := by
  have hti : t ∈ Icc 0 (D.L ω) := Ioo_subset_Icc_self ht.1
  have hK : D.nodes ω ⊆ Icc 0 (D.L ω) := nearestParams_nodes_subset_Icc (hΩ.path ω hω)
  have hmono := hstrict.monotoneOn
  have h0 := hΩ.param_zero ω hω z
  have hL := hΩ.param_length ω hω z
  have hLmem : D.L ω ∈ Icc 0 (D.L ω) := ⟨(hΩ.path ω hω).length_pos.le, le_rfl⟩
  have h0mem : (0 : ℝ) ∈ Icc 0 (D.L ω) := ⟨le_rfl, (hΩ.path ω hω).length_pos.le⟩
  have hmem (s : ℝ) (hs : s ∈ D.nodes ω) : rParam D.L D.b ω z s ∈ D.nodes (latticeShift z ω) :=
    himage ▸ mem_image_of_mem _ hs
  have hpre (v : ℝ) (hv : v ∈ D.nodes (latticeShift z ω)) :
      ∃ s ∈ D.nodes ω, rParam D.L D.b ω z s = v := by
    rw [← himage] at hv
    exact hv
  obtain ⟨hlow, hlow_le⟩ := D.tLower_mem ω hti
  obtain ⟨hup, hup_ge⟩ := D.tUpper_mem ω hti
  constructor
  · refine le_antisymm ?_ ?_
    · refine D.le_tLower _ ht' ⟨hmem _ hlow, ?_, hmono (hK hlow) hti hlow_le.2⟩
      have := hmono h0mem (hK hlow) (hK hlow).1
      rwa [h0] at this
    · obtain ⟨hl', hl'le⟩ := D.tLower_mem (latticeShift z ω) ht'
      obtain ⟨s, hs, hsr⟩ := hpre _ hl'
      have hst : s ≤ t := by
        by_contra hlt
        have h1 := hstrict hti (hK hs) (not_le.mp hlt)
        rw [hsr] at h1
        exact absurd h1 (not_lt.mpr hl'le.2)
      rw [← hsr]
      exact hmono (hK hs) (hK hlow) (D.le_tLower ω hti ⟨hs, (hK hs).1, hst⟩)
  · refine le_antisymm ?_ ?_
    · obtain ⟨hu', hu'le⟩ := D.tUpper_mem (latticeShift z ω) ht'
      obtain ⟨s, hs, hsr⟩ := hpre _ hu'
      have hst : t ≤ s := by
        by_contra hlt
        have h1 := hstrict (hK hs) hti (not_le.mp hlt)
        rw [hsr] at h1
        exact absurd h1 (not_lt.mpr hu'le.1)
      rw [← hsr]
      exact hmono (hK hup) (hK hs) (D.tUpper_le ω hti ⟨hs, hst, (hK hs).2⟩)
    · refine D.tUpper_le _ ht' ⟨hmem _ hup, hmono hti (hK hup) hup_ge.1, ?_⟩
      have := hmono (hK hup) hLmem (hK hup).2
      rwa [hL] at this

/-! ### Strict monotonicity of `r_z` from the variation identity

The variation-parametrization lemma states that `r_z` is an increasing bi-Lipschitz bijection `[0, 𝔏(ω)] → [0, 𝔏(θ_z ω)]`. The
strict monotonicity (indeed the bounds `2^{-‖z‖₁} (t - s) ≤ r_z(t) - r_z(s) ≤ 2^{‖z‖₁} (t - s)`) follows from the
variation identity and `c_{e-z} ≥ 2^{-‖z‖₁} c_e`. -/

section Strict

variable {ω : Config} {Gm Ga Gb : Config → Vertex → Ray} {L : ℝ} {Lf : Config → ℝ} {B : Config → ℝ → Cocycle}
  {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}

private theorem nearestParams_summable_integral
    (hVP : VariationPath ω Ga Gb L (B ω) τ σ Ba Bb) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
    Summable fun e : EdgeIndex =>
      edgeCoeff e * ∫ r in s..t, |deriv (fun p => edgeValue (B ω p) e) r| := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp only [intervalIntegral.integral_same, mul_zero]
    exact summable_zero
  · by_contra hns
    have h := hVP.variation_identity s t hs hst ht
    rw [tsum_eq_zero_of_not_summable hns] at h
    linarith

private theorem nearestParams_edgeCoeff_le_shift (z : Vertex) (e : EdgeIndex) :
    edgeCoeff e ≤ (2 : ℝ) ^ (|z.1| + |z.2|) * edgeCoeff (shiftEdge z e) := by
  have h := edgeCoeff_shiftEdge_le (-z) (shiftEdge z e)
  have h1 : shiftEdge (-z) (shiftEdge z e) = e := by
    simp [shiftEdge]
  simpa [h1] using h

private theorem nearestParams_rParam_eq_tsum
    (hVP : VariationPath ω Ga Gb L (B ω) τ σ Ba Bb) (z : Vertex) {t : ℝ} (ht : t ∈ Icc 0 L) :
    rParam Lf B ω z t = ∑' e : EdgeIndex, edgeCoeff (shiftEdge z e) *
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
  have hsm : Summable fun e : EdgeIndex => edgeCoeff (shiftEdge z e) *
      ∫ r in (0 : ℝ)..t, |deriv (fun p => edgeValue (B ω p) e) r| := by
    refine ((nearestParams_summable_integral hVP le_rfl ht.1 ht.2).mul_left
      ((2 : ℝ) ^ (|z.1| + |z.2|))).of_nonneg_of_le
      (fun e => mul_nonneg (edgeCoeff_pos _).le (integral_abs_deriv_edge_bounds hVP e ht).1)
      (fun e => ?_)
    have := mul_le_mul_of_nonneg_right (edgeCoeff_shiftEdge_le z e)
      (integral_abs_deriv_edge_bounds hVP e ht).1
    simpa only [mul_assoc] using this
  have h := integral_tsum_of_summable_integral_norm hint (by simpa only [hnorm] using hsm)
  rw [← h]
  apply tsum_congr
  intro e
  rw [integral_const_mul, intervalIntegral.integral_of_le ht.1]

/-- The increments of the shifted parameter are comparable to those of the parameter:
`2^{-‖z‖₁} (t - s) ≤ r_z(t) - r_z(s) ≤ 2^{‖z‖₁} (t - s)`. -/
theorem nearestParams_rParam_sub_bounds
    (hVP : VariationPath ω Ga Gb L (B ω) τ σ Ba Bb) (z : Vertex) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ L) :
    ((2 : ℝ) ^ (|z.1| + |z.2|))⁻¹ * (t - s) ≤
        rParam Lf B ω z t - rParam Lf B ω z s ∧
      rParam Lf B ω z t - rParam Lf B ω z s ≤
        (2 : ℝ) ^ (|z.1| + |z.2|) * (t - s) := by
  have hsI : s ∈ Icc 0 L := ⟨hs, hst.trans ht⟩
  have htI : t ∈ Icc 0 L := ⟨hs.trans hst, ht⟩
  set K : ℝ := (2 : ℝ) ^ (|z.1| + |z.2|) with hK
  have hKpos : 0 < K := zpow_pos (by norm_num) _
  set I : EdgeIndex → ℝ := fun e => ∫ r in s..t, |deriv (fun p => edgeValue (B ω p) e) r| with hI
  have hInn (e : EdgeIndex) : 0 ≤ I e :=
    intervalIntegral.integral_nonneg hst (fun _ _ => abs_nonneg _)
  have hsumI : Summable fun e : EdgeIndex => edgeCoeff e * I e :=
    nearestParams_summable_integral hVP hs hst ht
  have hid : ∑' e : EdgeIndex, edgeCoeff e * I e = t - s :=
    (hVP.variation_identity s t hs hst ht).symm
  have hsum_of (u : ℝ) (hu : u ∈ Icc 0 L) : Summable fun e : EdgeIndex => edgeCoeff (shiftEdge z e) *
      ∫ r in (0 : ℝ)..u, |deriv (fun p => edgeValue (B ω p) e) r| := by
    refine ((nearestParams_summable_integral hVP le_rfl hu.1 hu.2).mul_left K).of_nonneg_of_le
      (fun e => mul_nonneg (edgeCoeff_pos _).le (integral_abs_deriv_edge_bounds hVP e hu).1)
      (fun e => ?_)
    have := mul_le_mul_of_nonneg_right (edgeCoeff_shiftEdge_le z e)
      (integral_abs_deriv_edge_bounds hVP e hu).1
    simpa only [mul_assoc] using this
  have hdiff (e : EdgeIndex) : (edgeCoeff (shiftEdge z e) *
        ∫ r in (0 : ℝ)..t, |deriv (fun p => edgeValue (B ω p) e) r|) -
      (edgeCoeff (shiftEdge z e) * ∫ r in (0 : ℝ)..s, |deriv (fun p => edgeValue (B ω p) e) r|) =
      edgeCoeff (shiftEdge z e) * I e := by
    rw [← mul_sub, hI]
    congr 1
    exact intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_abs_deriv_edge hVP e le_rfl htI.1 htI.2)
      (intervalIntegrable_abs_deriv_edge hVP e le_rfl hsI.1 hsI.2)
  have hsumD : Summable fun e : EdgeIndex => edgeCoeff (shiftEdge z e) * I e := by
    refine ((hsum_of t htI).sub (hsum_of s hsI)).congr (fun e => ?_)
    exact hdiff e
  have hr : rParam Lf B ω z t - rParam Lf B ω z s =
      ∑' e : EdgeIndex, edgeCoeff (shiftEdge z e) * I e := by
    rw [nearestParams_rParam_eq_tsum hVP z htI, nearestParams_rParam_eq_tsum hVP z hsI,
      ← (hsum_of t htI).tsum_sub (hsum_of s hsI)]
    exact tsum_congr hdiff
  rw [hr]
  constructor
  · have hlow : ∑' e : EdgeIndex, K⁻¹ * (edgeCoeff e * I e) ≤
        ∑' e : EdgeIndex, edgeCoeff (shiftEdge z e) * I e := by
      refine (hsumI.mul_left K⁻¹).tsum_le_tsum (fun e => ?_) hsumD
      have h1 := nearestParams_edgeCoeff_le_shift z e
      have h2 : K⁻¹ * edgeCoeff e ≤ edgeCoeff (shiftEdge z e) := by
        rw [inv_mul_le_iff₀ hKpos]
        exact h1
      calc K⁻¹ * (edgeCoeff e * I e) = (K⁻¹ * edgeCoeff e) * I e := by ring
        _ ≤ edgeCoeff (shiftEdge z e) * I e := mul_le_mul_of_nonneg_right h2 (hInn e)
    rwa [tsum_mul_left, hid] at hlow
  · have hup : ∑' e : EdgeIndex, edgeCoeff (shiftEdge z e) * I e ≤
        ∑' e : EdgeIndex, K * (edgeCoeff e * I e) := by
      refine hsumD.tsum_le_tsum (fun e => ?_) (hsumI.mul_left K)
      have h1 := edgeCoeff_shiftEdge_le z e
      calc edgeCoeff (shiftEdge z e) * I e ≤ (K * edgeCoeff e) * I e :=
            mul_le_mul_of_nonneg_right h1 (hInn e)
        _ = K * (edgeCoeff e * I e) := by ring
    rwa [tsum_mul_left, hid] at hup

/-- The shifted parameter `r_z` is strictly increasing on `[0, 𝔏]` for a variation path. -/
theorem nearestParams_strictMonoOn_rParam (hVP : VariationPath ω Ga Gb L (B ω) τ σ Ba Bb) (z : Vertex) :
    StrictMonoOn (rParam Lf B ω z) (Icc 0 L) := by
  intro s hs t ht hst
  have h := (nearestParams_rParam_sub_bounds (Lf := Lf) hVP z hs.1 hst.le ht.2).1
  have hpos : 0 < ((2 : ℝ) ^ (|z.1| + |z.2|))⁻¹ * (t - s) :=
    mul_pos (inv_pos.mpr (zpow_pos (by norm_num) _)) (sub_pos.mpr hst)
  linarith

/-- The shifted parameter `r_z` is Lipschitz, hence continuous, on `[0, 𝔏]` for a variation path. -/
theorem nearestParams_continuousOn_rParam (hVP : VariationPath ω Ga Gb L (B ω) τ σ Ba Bb) (z : Vertex) :
    ContinuousOn (rParam Lf B ω z) (Icc 0 L) := by
  have hKpos : 0 < (2 : ℝ) ^ (|z.1| + |z.2|) := zpow_pos (by norm_num) _
  have hlip : LipschitzOnWith ⟨(2 : ℝ) ^ (|z.1| + |z.2|), hKpos.le⟩
      (rParam Lf B ω z) (Icc 0 L) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change |rParam Lf B ω z x - rParam Lf B ω z y| ≤
      (2 : ℝ) ^ (|z.1| + |z.2|) * |x - y|
    rcases le_total x y with hxy | hxy
    · have h := nearestParams_rParam_sub_bounds (Lf := Lf) hVP z hx.1 hxy hy.2
      have hmono := (nearestParams_strictMonoOn_rParam (Lf := Lf) hVP z).monotoneOn hx hy hxy
      have e1 : |rParam Lf B ω z x - rParam Lf B ω z y| =
          rParam Lf B ω z y - rParam Lf B ω z x := by
        rw [abs_sub_comm]
        exact abs_of_nonneg (by linarith)
      have e2 : |x - y| = y - x := by
        rw [abs_sub_comm]
        exact abs_of_nonneg (by linarith)
      rw [e1, e2]
      linarith [h.2]
    · have h := nearestParams_rParam_sub_bounds (Lf := Lf) hVP z hy.1 hxy hx.2
      have hmono := (nearestParams_strictMonoOn_rParam (Lf := Lf) hVP z).monotoneOn hy hx hxy
      have e1 : |rParam Lf B ω z x - rParam Lf B ω z y| =
          rParam Lf B ω z x - rParam Lf B ω z y :=
        abs_of_nonneg (by linarith)
      have e2 : |x - y| = x - y := abs_of_nonneg (by linarith)
      rw [e1, e2]
      linarith [h.2]
  exact hlip.continuousOn

end Strict

/-! ### The clause `r_z(K(ω)) = K(θ_z ω)` of the variation-parametrization lemma -/

section Image

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

end Image

/-! ### Covariance of the nearest parameters from the covariance of the parameters of the rays, or from injectivity of `t ↦ b_t` -/

section Final

/-- Covariance of the nearest parameters (`tLower_tUpper_covariant`) from the single clause `r_z(K(ω)) = K(θ_z ω)` of the parametrization lemma: the strict
monotonicity of `r_z` is derived from the variation identity. -/
theorem tLower_tUpper_covariant_route_of_image {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ω : Config}
    (hω : ω ∈ Ω) {t : ℝ} (ht : t ∈ D.goodTimes ω) (z : Vertex)
    (himage : rParam D.L D.b ω z '' D.nodes ω = D.nodes (latticeShift z ω))
    (ht' : rParam D.L D.b ω z t ∈ Icc 0 (D.L (latticeShift z ω))) :
    rParam D.L D.b ω z (D.tLower ω t (Ioo_subset_Icc_self ht.1)) =
        D.tLower (latticeShift z ω) (rParam D.L D.b ω z t) ht' ∧
      rParam D.L D.b ω z (D.tUpper ω t (Ioo_subset_Icc_self ht.1)) =
        D.tUpper (latticeShift z ω) (rParam D.L D.b ω z t) ht' :=
  tLower_tUpper_covariant_route_of_nodes hΩ hω ht z
    (nearestParams_strictMonoOn_rParam (Lf := D.L) (B := D.b) (hΩ.path ω hω) z) himage ht'

/-- `r_z(t^±(ω)) = (r_z t)^±(θ_z ω)` on `Ω_**`,
from the field `nodes_covariant` of `IsContourEvent` and the strict monotonicity of `r_z`. -/
theorem tLower_tUpper_covariant_route {P : Measure Config} [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ω : Config} (hω : ω ∈ Ω) {t : ℝ}
    (ht : t ∈ D.goodTimes ω) (z : Vertex)
    (ht' : rParam D.L D.b ω z t ∈ Icc 0 (D.L (latticeShift z ω))) :
    rParam D.L D.b ω z (D.tLower ω t (Ioo_subset_Icc_self ht.1)) =
        D.tLower (latticeShift z ω) (rParam D.L D.b ω z t) ht' ∧
      rParam D.L D.b ω z (D.tUpper ω t (Ioo_subset_Icc_self ht.1)) =
        D.tUpper (latticeShift z ω) (rParam D.L D.b ω z t) ht' :=
  tLower_tUpper_covariant_route_of_image hΩ hω ht z (hΩ.nodes_covariant ω hω z) ht'

end Final

end AhlbergHoffman.A2.PartE
