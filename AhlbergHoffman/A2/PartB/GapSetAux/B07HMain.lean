/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B07HDet
public import AhlbergHoffman.A2.PartB.GapSetAux.Reference
public import AhlbergHoffman.A2.PartB.GapSetAux.SlopeSector
public import AhlbergHoffman.A2.PartA.LabelAuxOrder
public import AhlbergHoffman.A2.PartA.RealizedSlopesAux

/-!
# `PlanarHitConv`

The planar order convexity of angular hitting classes, from the deterministic step, the exterior
reference ray and the direction facts for canonical families and the inclusion of the direction set in
`S_a ∪ S_b` (stated as premises).
-/

@[expose] public section

open Filter Set Complex Real MeasureTheory
open scoped Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartB AhlbergHoffman.A2.PartB.Late
open AhlbergHoffman.A2.PartB.GapSetAux

namespace AhlbergHoffman.A2.PartB.B07H

theorem crossN_pos_of_slopeCCW {a b rE : Plane →L[ℝ] ℝ} (hrE : ∀ x, rE x = - a x)
    (hS : SlopeCCW a b rE) : 0 < crossN a b := by
  have hrE' : rE = -a := by ext x; simp [hrE]
  have hn : PartA.slopeNormal rE = - PartA.slopeNormal a := by
    rw [hrE']; exact PartA.slopeNormal_neg' a
  unfold SlopeCCW at hS
  change ArgCCW (PartA.slopeNormal a) (PartA.slopeNormal b) (PartA.slopeNormal rE) at hS
  rw [hn] at hS
  have ha0 : PartA.slopeNormal a ≠ 0 := hS.1
  have hb0 : PartA.slopeNormal b ≠ 0 := hS.2.1
  have h2 := (PartA.argCCW_mul_right_iff ha0 hb0 (neg_ne_zero.mpr ha0)
    (inv_ne_zero ha0)).mpr hS
  rw [mul_inv_cancel₀ ha0, neg_mul, mul_inv_cancel₀ ha0] at h2
  obtain ⟨-, -, -, h3⟩ := h2
  rw [Complex.arg_one, Complex.arg_neg_one] at h3
  set w := PartA.slopeNormal b * (PartA.slopeNormal a)⁻¹ with hw
  have hlt : 0 < w.arg ∧ w.arg < π := by
    rcases h3 with h | h | h
    · exact h
    · linarith [h.2, Real.pi_pos]
    · linarith [h.1, Real.pi_pos]
  have hw0 : w ≠ 0 := mul_ne_zero hb0 (inv_ne_zero ha0)
  have him : 0 < w.im := by
    rw [← Complex.norm_mul_sin_arg w]
    exact mul_pos (norm_pos_iff.mpr hw0) (Real.sin_pos_of_pos_of_lt_pi hlt.1 hlt.2)
  have e : w.im = crossN a b / ‖PartA.slopeNormal a‖ ^ 2 := by
    rw [hw, Complex.inv_def, crossN]
    have : (Complex.normSq (PartA.slopeNormal a)) = ‖PartA.slopeNormal a‖ ^ 2 := by
      rw [Complex.sq_norm]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im, ← this]
    field_simp
    ring
  rw [e] at him
  have hpos : 0 < ‖PartA.slopeNormal a‖ ^ 2 := by positivity
  exact (div_pos_iff_of_pos_right hpos).mp him

theorem slopeCCW_gap_exterior {P : Measure Config} {a b qU rE : Plane →L[ℝ] ℝ} {μ : PlaneNorm}
    (hab : IsGap (slopeSet P) a b) (hqUD : qU ∈ slopeSet P) (haS : IsSupporting μ a)
    (hbS : IsSupporting μ b) (hqUS : IsSupporting μ qU)
    (hqU : ∀ x : Plane, qU x = a (planeRot (planeRot (planeRot x))))
    (hrE : ∀ x : Plane, rE x = a (planeRot (planeRot x))) : SlopeCCW a b rE := by
  have hqUeq : qU = quarterRotateSlope (quarterRotateSlope (quarterRotateSlope a)) := by
    ext x
    simp [quarterRotateSlope, hqU, PartA.planeRotL_apply]
  have hrEeq : rE = quarterRotateSlope (quarterRotateSlope a) := by
    ext x
    simp [quarterRotateSlope, hrE, PartA.planeRotL_apply]
  have hsect : SlopeCCW qU rE a := by
    rw [hqUeq, hrEeq]
    exact slopeCCW_rot3_rot2_self_of_supporting haS
  have hsect' : SlopeCCW a qU rE := ArgCCW.rotate (ArgCCW.rotate (show ArgCCW _ _ _ from hsect))
  have hau : a ≠ qU := by
    intro h
    have hz := PartA.slopeNormal_ne_zero_of_supporting haS
    have h3 : PartA.slopeNormal qU = (-Complex.I) * ((-Complex.I) * ((-Complex.I) *
        PartA.slopeNormal a)) := by
      rw [hqUeq, slopeNormal_quarterRotate, slopeNormal_quarterRotate, slopeNormal_quarterRotate]
    rw [← h] at h3
    have h4 : (1 - Complex.I) * PartA.slopeNormal a = 0 := by
      linear_combination h3 + (-(Complex.I * PartA.slopeNormal a)) * Complex.I_sq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have := congrArg Complex.im h5
      simp at this
    · exact hz h5
  rcases gap_endpoint_before_reference hab hqUD haS hbS hqUS hau with hbq | hsl
  · rw [hbq]; exact hsect'
  · exact PartA.slopeCCW_trans hsl hsect'

theorem planarHitConv_of (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    (hrot : ∀ s : Plane →L[ℝ] ℝ, s ∈ slopeSet P →
      ∃ s' ∈ slopeSet P, ∀ x : Plane, s' x = s (planeRot x))
    (hA21 : ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ → IsCanonicalFamily P G₃ r₃ →
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    (hA15 : ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc μ r)
    (hsupp : ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → IsSupporting μ r)
    (hB12 : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) →
      dir g ⊆ contactArc μ a ∪ contactArc μ b) :
    B07.PlanarHitConv P Ga Gb := by
  obtain ⟨qU, rE, FU, FE, hFU, hFE, hqU, hrE⟩ := exists_rotated_reference_families P
    (show a ∈ slopeSet P from hab.1) hrot
  have haS := hsupp hGa
  have hbS := hsupp hGb
  have hqUS := hsupp hFU
  have hslope : SlopeCCW a b rE :=
    slopeCCW_gap_exterior hab ⟨FU, hFU⟩ haS hbS hqUS hqU hrE
  have hrE' : ∀ x, rE x = - a x := fun x => by
    rw [hrE x, PartA.planeRot_planeRot, map_neg]
  have hD := crossN_pos_of_slopeCCW hrE' hslope
  filter_upwards [A2.ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1, hFE.1.2.1, hGa.1.2.2.2,
    hGb.1.2.2.2, hA21 hGa hGb hFE, hA15 hGa, hA15 hFE, hB12] with ω hω hGaR hGbR hFER hcoa hcob
    hordω hdirA hdirE hdirG
  intro O hO g₁ g₂ g h₁ h₂ hg c₁ c₂ m₁ m₂
  exact hit_det hω haS hbS hrE' hD hGaR hGbR hFER hcoa hcob (fun x => (hordω x).2 hslope) hdirA
    hdirE hdirG hO h₁ h₂ hg c₁ c₂ m₁ m₂

end AhlbergHoffman.A2.PartB.B07H
