/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.BasicHeight
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2CommonValue
public import AhlbergHoffman.A2.PartA.LabelAuxOrder

/-!
# Strict monotonicity of the horizontal chart

Positive contact heights make the horizontal
coordinate injective. Ordered horizontal coordinates give positive determinants
of clockwise normals. A reversed pair in the chart would place an antipodal
contact in the same arc, contradicting (C1).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux
open PartA

namespace ConeConfinementAux

theorem contact_vertical_pos {μ : PlaneNorm} {J : Chart} (hc : J.C1 μ)
    {r : Slope} (hr : r ∈ J.arc μ) {u : Plane} (hu : u ∈ contactArc μ r) : 0 < u 1 := by
  have h := contact_cone hc hr hu
  have hs : 0 ≤ sJ := by norm_num [sJ]
  exact lt_of_le_of_lt (mul_nonneg (mul_nonneg (by norm_num) hs) (abs_nonneg _)) h

theorem not_neg_mem_chart {μ : PlaneNorm} {J : Chart} (hc : J.C1 μ)
    {r : Slope} (hr : r ∈ J.arc μ) : -r ∉ J.arc μ := by
  intro hn
  obtain ⟨u, hu⟩ := Convex.IsSupporting.contactArc_nonempty hr.1
  have hp := contact_vertical_pos hc hr hu
  have hm := contact_vertical_pos hc hn (R418.Allrays.mem_contactArc_neg hu)
  simp only [PiLp.neg_apply] at hm
  linarith

theorem eq_of_chart_r_eq {μ : PlaneNorm} {r s : Slope}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s)
    (hru : ∀ u ∈ contactArc μ r, 0 < u 1)
    (hsu : ∀ u ∈ contactArc μ s, 0 < u 1) (he : Chart.r r = Chart.r s) : r = s := by
  obtain ⟨u, hu⟩ := Convex.IsSupporting.contactArc_nonempty hr
  obtain ⟨v, hv⟩ := Convex.IsSupporting.contactArc_nonempty hs
  have h₁ := Convex.IsSupporting.le μ.2 hs u
  have h₂ := Convex.IsSupporting.le μ.2 hr v
  rw [hu.2] at h₁
  rw [hv.2] at h₂
  rw [functional_apply_eq_slopeNormal s u, functional_apply_eq_slopeNormal r u] at h₁
  rw [functional_apply_eq_slopeNormal r v, functional_apply_eq_slopeNormal s v] at h₂
  have he' : (slopeNormal r).re = (slopeNormal s).re := he
  have ht : (slopeNormal r).im = (slopeNormal s).im := by
    have h₃ : ((slopeNormal s).im - (slopeNormal r).im) * u 1 ≤ 0 := by
      rw [he'] at h₁
      nlinarith only [h₁]
    have h₄ : ((slopeNormal r).im - (slopeNormal s).im) * v 1 ≤ 0 := by
      rw [he'] at h₂
      nlinarith only [h₂]
    have : (slopeNormal s).im - (slopeNormal r).im ≤ 0 := by nlinarith [hru u hu]
    have : (slopeNormal r).im - (slopeNormal s).im ≤ 0 := by nlinarith [hsu v hv]
    linarith
  exact slopeNormal_injective (Complex.ext he' ht)

theorem normal_det_pos_of_chart_r_lt {μ : PlaneNorm} {r s : Slope}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s)
    (hru : ∀ u ∈ contactArc μ r, 0 < u 1)
    (hsu : ∀ u ∈ contactArc μ s, 0 < u 1)
    (hne : s ≠ -r) (hlt : Chart.r r < Chart.r s) :
    0 < complexDet (slopeNormal s) (slopeNormal r) := by
  obtain ⟨u, hu⟩ := Convex.IsSupporting.contactArc_nonempty hr
  obtain ⟨v, hv⟩ := Convex.IsSupporting.contactArc_nonempty hs
  have hyu := hru u hu
  have hyv := hsu v hv
  have hmu : 0 < μ.1 u := Convex.pos_of_ne_zero μ.2 (by
    intro he; have h := hu.1; rw [he, norm_zero] at h; norm_num at h)
  have hmv : 0 < μ.1 v := Convex.pos_of_ne_zero μ.2 (by
    intro he; have h := hv.1; rw [he, norm_zero] at h; norm_num at h)
  have hub := Convex.abs_le_of_le (Convex.IsSupporting.le μ.2 hs) u
  have hvb := Convex.abs_le_of_le (Convex.IsSupporting.le μ.2 hr) v
  have huR := hu.2.symm
  have hvS := hv.2.symm
  have hsu' := abs_le.mp hub
  have hrv' := abs_le.mp hvb
  rw [functional_apply_eq_slopeNormal r u] at huR
  rw [functional_apply_eq_slopeNormal s v] at hvS
  rw [functional_apply_eq_slopeNormal s u] at hsu'
  rw [functional_apply_eq_slopeNormal r v] at hrv'
  change (slopeNormal r).re < (slopeNormal s).re at hlt
  let D := complexDet (slopeNormal s) (slopeNormal r)
  have hidu : D * u 1 = (slopeNormal s).re * μ.1 u -
      (slopeNormal r).re * ((slopeNormal s).re * u 0 + (slopeNormal s).im * u 1) := by
    dsimp [D, complexDet]
    linear_combination (slopeNormal s).re * huR
  have hidv : D * v 1 = (slopeNormal s).re *
      ((slopeNormal r).re * v 0 + (slopeNormal r).im * v 1) - (slopeNormal r).re * μ.1 v := by
    dsimp [D, complexDet]
    linear_combination -(slopeNormal r).re * hvS
  by_cases hr0 : 0 ≤ (slopeNormal r).re
  · have hbound := mul_le_mul_of_nonneg_left hsu'.2 hr0
    have hp : 0 < ((slopeNormal s).re - (slopeNormal r).re) * μ.1 u := mul_pos (sub_pos.mpr hlt) hmu
    have : 0 < D * u 1 := by nlinarith only [hidu, hbound, hp]
    exact pos_of_mul_pos_left this hyu.le
  by_cases hs0 : (slopeNormal s).re ≤ 0
  · have hbound := mul_le_mul_of_nonpos_left hrv'.2 hs0
    have hp : 0 < ((slopeNormal s).re - (slopeNormal r).re) * μ.1 v := mul_pos (sub_pos.mpr hlt) hmv
    have : 0 < D * v 1 := by nlinarith only [hidv, hbound, hp]
    exact pos_of_mul_pos_left this hyv.le
  have hrn : (slopeNormal r).re < 0 := lt_of_not_ge hr0
  have hsp : 0 < (slopeNormal s).re := lt_of_not_ge hs0
  have hb₁ := mul_le_mul_of_nonpos_left hsu'.1 hrn.le
  have hb₂ := mul_le_mul_of_nonneg_left hrv'.1 hsp.le
  by_contra hD
  have hD' : D ≤ 0 := le_of_not_gt hD
  have hd₁ := mul_nonpos_of_nonpos_of_nonneg hD' hyu.le
  have hd₂ := mul_nonpos_of_nonpos_of_nonneg hD' hyv.le
  have hsum₁ : ((slopeNormal s).re + (slopeNormal r).re) * μ.1 u ≤ 0 := by
    nlinarith only [hidu, hb₁, hd₁]
  have hsum₂ : 0 ≤ ((slopeNormal s).re + (slopeNormal r).re) * μ.1 v := by
    nlinarith only [hidv, hb₂, hd₂]
  have hsum : (slopeNormal s).re = -(slopeNormal r).re := by
    have : (slopeNormal s).re + (slopeNormal r).re ≤ 0 := by nlinarith only [hsum₁, hmu]
    have := (mul_nonneg_iff_of_pos_right hmv).mp hsum₂
    linarith
  have hd0 : D = 0 := by
    rw [hsum] at hidu hb₁
    have : 0 ≤ D * u 1 := by nlinarith only [hidu, hb₁]
    exact le_antisymm hD' (nonneg_of_mul_nonneg_left this hyu)
  have him : (slopeNormal s).im = -(slopeNormal r).im := by
    change (slopeNormal s).re * (slopeNormal r).im -
      (slopeNormal s).im * (slopeNormal r).re = 0 at hd0
    rw [hsum] at hd0
    have he : (slopeNormal r).re * ((slopeNormal s).im + (slopeNormal r).im) = 0 := by
      nlinarith only [hd0]
    have := (mul_eq_zero.mp he).resolve_left hrn.ne
    linarith
  apply hne
  apply slopeNormal_injective
  apply Complex.ext
  · simpa [slopeNormal] using hsum
  · simpa [slopeNormal] using him

theorem chart_subarc_mem {μ : PlaneNorm} {J : Chart} {r s t : Slope}
    (hs : s ∈ J.arc μ) (ht : IsSupporting μ t)
    (horder : (r = J.ρl ∧ s ≠ J.ρl) ∨ SlopeCCW s r J.ρl)
    (hbetween : SlopeCCW s t r) : t ∈ J.arc μ := by
  have hstl : SlopeCCW s t J.ρl := by
    rcases horder with ⟨rfl, -⟩ | h
    · exact hbetween
    · exact slopeCCW_trans hbetween h
  refine ⟨ht, Or.inr (Or.inr ?_)⟩
  rcases hs.2 with he | he | he
  · rw [he] at hstl
    exact False.elim ((slopeCCW_pairwise_ne hstl).2.2 rfl)
  · simpa only [he] using hstl
  · exact (slopeCCW_trans he.rotate.rotate hstl.rotate.rotate).rotate

end ConeConfinementAux

theorem Route.F230 : Stmt.F230 := by
  intro μ J hc r hr s hs ho
  have hp (t : Slope) (ht : t ∈ J.arc μ) :=
    fun u hu => ConeConfinementAux.contact_vertical_pos hc ht (u := u) hu
  have hne : r ≠ s := by
    rcases ho with ⟨rfl, h⟩ | h
    · exact h.symm
    · exact (slopeCCW_pairwise_ne h).1.symm
  have hneq : Chart.r r ≠ Chart.r s := fun he =>
    hne (ConeConfinementAux.eq_of_chart_r_eq hr.1 hs.1 (hp r hr) (hp s hs) he)
  rcases lt_or_gt_of_ne hneq with h | h
  · exact h
  have hdet := ConeConfinementAux.normal_det_pos_of_chart_r_lt hs.1 hr.1
    (hp s hs) (hp r hr) (fun he => ConeConfinementAux.not_neg_mem_chart hc hs (he ▸ hr)) h
  have hns : s ≠ -r := by
    intro he
    exact ConeConfinementAux.not_neg_mem_chart hc hr (he ▸ hs)
  have hrn : r ≠ -r := by
    intro he
    exact ConeConfinementAux.not_neg_mem_chart hc hr (he ▸ hr)
  have hmid : SlopeCCW s (-r) r := by
    apply slopeCCW_of_two_nonneg_normal_dets hs.1 (R418.Allrays.isSupporting_neg hr.1) hr.1
      hns hrn.symm hne.symm
    · dsimp [complexDet, slopeNormal] at hdet ⊢
      simp only [neg_apply]
      nlinarith only [hdet]
    · simp [complexDet, slopeNormal, mul_comm]
  exact False.elim (ConeConfinementAux.not_neg_mem_chart hc hr
    (ConeConfinementAux.chart_subarc_mem hs (R418.Allrays.isSupporting_neg hr.1) ho hmid))

end AhlbergHoffman.A2.PartF
