/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFaceWedges
public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFaceArcs
public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFaceAngles
public import AhlbergHoffman.A2.PartC.Obligations.Strip
public import AhlbergHoffman.R418.Allrays.Setup

/-! # Assembly of the shared-face brackets -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem antipode_not_mem_contactArc {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} {a : Plane}
    (ha : a ∈ contactArc μ r) : -a ∉ contactArc μ r := by
  intro hna
  have ha0 : a ≠ 0 := by intro h; have hh := ha.1; simp only [h, norm_zero, zero_ne_one] at hh
  have hp := Convex.pos_of_ne_zero μ.2 ha0
  have hh := hna.2
  rw [map_neg_eq_map, map_neg] at hh
  linarith only [ha.2, hh, hp]

theorem unitDir_sub_swap (u v : ℤ × ℤ) : unitDir (u - v) = -unitDir (v - u) := by
  have he : toPlane (u - v) = -toPlane (v - u) := by
    rw [R418.toPlane_sub, R418.toPlane_sub, neg_sub]
  rw [unitDir, he, norm_neg, smul_neg]
  rfl

theorem tendsto_midpoint_of_oriented_directed_rays (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (μ : PlaneNorm)
    {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r)
    {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ)
    (hξpos : ∀ z ∈ contactArc μ r, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1)
    (Ga Gb Gna Gnb : Config → ℕ → ℤ × ℤ)
    (hmeas : ∀ k, Measurable (fun ω => Ga ω k) ∧ Measurable (fun ω => Gb ω k) ∧
      Measurable (fun ω => Gna ω k) ∧ Measurable (fun ω => Gnb ω k))
    {a b w : Plane} (ha : a ∈ contactArc μ r) (hb : b ∈ contactArc μ r)
    (horder : ArgCCW (InnerCone.complexOfPlane b) (-InnerCone.complexOfPlane a)
      (InnerCone.complexOfPlane a))
    (hbetween : ArgCCW (InnerCone.complexOfPlane a) (InnerCone.complexOfPlane w)
      (InnerCone.complexOfPlane b))
    (hgood : ∀ᵐ ω ∂P, Ga ω ∈ rays ω 0 ∧ Gb ω ∈ rays ω 0 ∧
      Gna ω ∈ rays ω 0 ∧ Gnb ω ∈ rays ω 0 ∧
      dir (Ga ω) = {a} ∧ dir (Gb ω) = {b} ∧ dir (Gna ω) = {-a} ∧ dir (Gnb ω) = {-b})
    (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop)
    (hz : Tendsto (fun k => ‖toPlane (v k - u k)‖) atTop atTop)
    (hdir : Tendsto (fun k => unitDir (v k - u k)) atTop (𝓝 w)) :
    Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k)}) atTop (𝓝 0) := by
  have horder1 : ArgCCW (InnerCone.complexOfPlane b) (InnerCone.complexOfPlane (-a))
      (InnerCone.complexOfPlane a) := by simpa only [map_neg] using horder
  have horder2 : ArgCCW (InnerCone.complexOfPlane (-b)) (InnerCone.complexOfPlane a)
      (InnerCone.complexOfPlane (-a)) := by
    have h := (argCCW_mul_left (k := (-1 : ℂ)) (by norm_num) horder.1 horder.2.1
      horder.2.2.1).mpr horder
    simpa only [neg_one_mul, neg_neg, map_neg] using h
  have hbetween2 : ArgCCW (InnerCone.complexOfPlane (-a)) (InnerCone.complexOfPlane (-w))
      (InnerCone.complexOfPlane (-b)) := by
    have h := (argCCW_mul_left (k := (-1 : ℂ)) (by norm_num) hbetween.1 hbetween.2.1
      hbetween.2.2.1).mpr hbetween
    simpa only [neg_one_mul, map_neg] using h
  have hgood1 : ∀ᵐ ω ∂P, Ga ω ∈ rays ω 0 ∧ Gb ω ∈ rays ω 0 ∧ Gna ω ∈ rays ω 0 ∧
      dir (Ga ω) = {a} ∧ dir (Gb ω) = {b} ∧ dir (Gna ω) = {-a} := by
    filter_upwards [hgood] with ω hg
    exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1⟩
  have hgood2 : ∀ᵐ ω ∂P, Gna ω ∈ rays ω 0 ∧ Gnb ω ∈ rays ω 0 ∧ Ga ω ∈ rays ω 0 ∧
      dir (Gna ω) = {-a} ∧ dir (Gnb ω) = {-b} ∧ dir (Ga ω) = {a} := by
    filter_upwards [hgood] with ω hg
    exact ⟨hg.2.2.1, hg.2.2.2.1, hg.1, hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2,
      hg.2.2.2.2.1⟩
  let B1 : ℕ → Set Config := fun k => shiftedWedgeEvent Ga Gb Gna (u k) (v k - u k)
  let B2 : ℕ → Set Config := fun k => shiftedWedgeEvent Gna Gnb Ga (v k) (u k - v k)
  have hB1 : Tendsto (fun k => P (B1 k)ᶜ) atTop (𝓝 0) :=
    tendsto_shifted_wedge_compl_of_singletons P hP Ga Gb Gna (fun k => (hmeas k).1)
      (fun k => (hmeas k).2.1) hgood1 horder1 hbetween u (fun k => v k - u k) hz hdir
  have hrevNorm : Tendsto (fun k => ‖toPlane (u k - v k)‖) atTop atTop := by
    simpa only [R418.toPlane_sub, norm_sub_rev] using hz
  have hrevDir : Tendsto (fun k => unitDir (u k - v k)) atTop (𝓝 (-w)) := by
    apply hdir.neg.congr
    intro k
    exact (unitDir_sub_swap (u k) (v k)).symm
  have hB2 : Tendsto (fun k => P (B2 k)ᶜ) atTop (𝓝 0) :=
    tendsto_shifted_wedge_compl_of_singletons P hP Gna Gnb Ga
      (fun k => (hmeas k).2.2.1) (fun k => (hmeas k).2.2.2)
      hgood2 horder2 hbetween2 v
      (fun k => u k - v k) hrevNorm hrevDir
  have hrays : ∀ᵐ ω ∂P, Ga ω ∈ rays ω 0 ∧ Gb ω ∈ rays ω 0 ∧ Gna ω ∈ rays ω 0 ∧
      Gna ω ∈ rays ω 0 ∧ Gnb ω ∈ rays ω 0 ∧ Ga ω ∈ rays ω 0 := by
    filter_upwards [hgood] with ω hg
    exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.1, hg.2.2.2.1, hg.1⟩
  have hext : ∀ᵐ ω ∂P, (Ga ω = Gb ω ∨ EndsCCW (Gb ω) (Gna ω) (Ga ω)) ∧
      (Gna ω = Gnb ω ∨ EndsCCW (Gnb ω) (Ga ω) (Gna ω)) := by
    filter_upwards [ae_isMetricConfig P hP, hgood1, hgood2] with ω hω h1 h2
    exact ⟨Or.inr (endsCCW_of_singleton_directions hω h1.2.1 h1.2.2.1 h1.1
      h1.2.2.2.2.1 h1.2.2.2.2.2 h1.2.2.2.1 horder1),
      Or.inr (endsCCW_of_singleton_directions hω h2.2.1 h2.2.2.1 h2.1
        h2.2.2.2.2.1 h2.2.2.2.2.2 h2.2.2.2.1 horder2)⟩
  have hdir1 : ∀ᵐ ω ∂P, dir (Ga ω) ⊆ contactArc μ r ∧ dir (Gb ω) ⊆ contactArc μ r ∧
      Disjoint (dir (Gna ω)) (contactArc μ r) := by
    filter_upwards [hgood1] with ω hg
    rw [hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2]
    exact ⟨singleton_subset_iff.mpr ha, singleton_subset_iff.mpr hb,
      disjoint_singleton_left.mpr (antipode_not_mem_contactArc ha)⟩
  have hdir2 : ∀ᵐ ω ∂P, dir (Gna ω) ⊆ contactArc μ (-r) ∧ dir (Gnb ω) ⊆ contactArc μ (-r) ∧
      Disjoint (dir (Ga ω)) (contactArc μ (-r)) := by
    filter_upwards [hgood2] with ω hg
    rw [hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2]
    refine ⟨singleton_subset_iff.mpr (R418.Allrays.mem_contactArc_neg ha),
      singleton_subset_iff.mpr (R418.Allrays.mem_contactArc_neg hb), ?_⟩
    apply disjoint_singleton_left.mpr
    simpa only [neg_neg] using antipode_not_mem_contactArc (R418.Allrays.mem_contactArc_neg ha)
  have hnegξ : ∀ z ∈ contactArc μ (-r), (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1 < 0 := by
    intro z hz
    have hh := hξpos (-z) (R418.Allrays.neg_mem_contactArc hz)
    simp only [PiLp.neg_apply, mul_neg] at hh
    linarith only [hh]
  let H : ℕ → Set Config := fun k => {ω | 0 ∈ geoSet ω (u k) (v k)}
  have hbracket : Tendsto (fun k => P (H k ∩ B1 k ∩ B2 k)) atTop (𝓝 0) := by
    have hc := tendsto_bracket_midpoint P hP hξ Ga Gb Gna Gna Gnb Ga
      (fun k => ⟨(hmeas k).1, (hmeas k).2.1, (hmeas k).2.2.1,
        (hmeas k).2.2.1, (hmeas k).2.2.2, (hmeas k).1⟩)
      (contactArc μ r) (contactArc μ (-r)) (fun _ hz => mem_sphere_zero_iff_norm.mpr hz.1)
      (Convex.isCompact_contactArc r) (isConnected_contactArc hr) hξpos
      (fun _ hz => mem_sphere_zero_iff_norm.mpr hz.1) (Convex.isCompact_contactArc (-r))
      (isConnected_contactArc (R418.Allrays.isSupporting_neg hr)) hnegξ hrays hext hdir1 hdir2 u v huv
    apply hc.congr
    intro k
    apply congrArg P
    ext ω
    exact and_assoc.symm
  exact tendsto_midpoint_of_bracket_and_complements P H B1 B2 hbracket hB1 hB2

end AhlbergHoffman.A2.PartC
