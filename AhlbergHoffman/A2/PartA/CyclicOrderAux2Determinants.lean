/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Chart
public import AhlbergHoffman.Infra.Convex.Countable
import all AhlbergHoffman.Infra.Convex.Countable

/-!
# Angular order and determinants of supporting normals and contact points
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

noncomputable def complexDet (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

theorem complexDet_swap (a b : ℂ) : complexDet a b = -complexDet b a := by
  dsimp only [complexDet]
  ring

theorem argCCW_of_two_nonneg_dets {a b c : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hAB : 0 ≤ complexDet a b) (hBC : 0 ≤ complexDet b c) : ArgCCW a b c := by
  have hzero (z : ℂ) (hz : ‖z‖ = 1) : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  have harg_inj {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
      (he : x.arg = y.arg) : x = y := by
    have h := (Complex.arg_eq_arg_iff (hzero x hx) (hzero y hy)).mp he
    simpa only [hx, hy, Complex.ofReal_one, div_one, one_mul] using h
  let d := star b
  have hd : d ≠ 0 := star_ne_zero.mpr (hzero b hb)
  have hdn : ‖d‖ = 1 := by simpa only [d, norm_star] using hb
  have hbd : b * d = 1 := by
    simpa only [starRingEnd_apply, hb, Complex.ofReal_one, one_pow] using Complex.mul_conj' b
  have han : ‖a * d‖ = 1 := by rw [norm_mul, ha, hdn, one_mul]
  have hcn : ‖c * d‖ = 1 := by rw [norm_mul, hc, hdn, one_mul]
  have hsr : (star b).re = b.re := by
    rw [← starRingEnd_apply]
    exact Complex.conj_re b
  have hsi : (star b).im = -b.im := by
    rw [← starRingEnd_apply]
    exact Complex.conj_im b
  have hAim : (a * d).im ≤ 0 := by
    dsimp only [d]
    rw [Complex.mul_im, hsr, hsi]
    dsimp only [complexDet] at hAB
    linarith
  have hCim : 0 ≤ (c * d).im := by
    dsimp only [d]
    rw [Complex.mul_im, hsr, hsi]
    dsimp only [complexDet] at hBC
    linarith
  have hAarg : (a * d).arg ≠ 0 := by
    intro he
    have harg : (a * d).arg = (1 : ℂ).arg := by simpa only [Complex.arg_one] using he
    have h := harg_inj han (norm_one : ‖(1 : ℂ)‖ = 1) harg
    rw [← hbd] at h
    exact hab (mul_right_cancel₀ hd h)
  have hCarg : (c * d).arg ≠ 0 := by
    intro he
    have harg : (c * d).arg = (1 : ℂ).arg := by simpa only [Complex.arg_one] using he
    have h := harg_inj hcn (norm_one : ‖(1 : ℂ)‖ = 1) harg
    rw [← hbd] at h
    exact hbc (mul_right_cancel₀ hd h).symm
  have hCpos : 0 < (c * d).arg :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hCim) hCarg.symm
  have hrot : ArgCCW (a * d) (b * d) (c * d) := by
    rw [hbd]
    rcases lt_or_ge (a * d).arg 0 with hAneg | hAnonneg
    · exact ⟨hzero _ han, one_ne_zero, hzero _ hcn, Or.inl (by
        simpa only [Complex.arg_one] using And.intro hAneg hCpos)⟩
    · have hAi0 : (a * d).im = 0 := le_antisymm hAim (Complex.arg_nonneg_iff.mp hAnonneg)
      have hAre : (a * d).re < 0 := lt_of_not_ge (fun hre =>
        hAarg (Complex.arg_eq_zero_iff.mpr ⟨hre, hAi0⟩))
      have hApi := Complex.arg_eq_pi_iff.mpr ⟨hAre, hAi0⟩
      have hCpi : (c * d).arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) (by
        intro he
        have h := harg_inj hcn han (he.trans hApi.symm)
        exact hac (mul_right_cancel₀ hd h).symm)
      exact ⟨hzero _ han, one_ne_zero, hzero _ hcn, Or.inr (Or.inl (by
        simpa only [Complex.arg_one, hApi] using And.intro hCpos hCpi))⟩
  exact (argCCW_mul_right_iff (hzero a ha) (hzero b hb) (hzero c hc) hd).mp hrot

theorem argCCW_two_pos_dets {a b c : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (h : ArgCCW a b c) :
    (0 < complexDet a b ∧ 0 < complexDet b c) ∨
      (0 < complexDet b c ∧ 0 < complexDet c a) ∨
      (0 < complexDet c a ∧ 0 < complexDet a b) := by
  have hnot : ∀ {a b c : ℂ}, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → ArgCCW a b c →
      ¬(complexDet a b ≤ 0 ∧ complexDet b c ≤ 0) := by
    intro a b c ha hb hc ho hnonpos
    obtain ⟨hab, hbc, hac⟩ := argCCW_pairwise_ne ho
    have hrev := argCCW_of_two_nonneg_dets hc hb ha hbc.symm hab.symm hac.symm
      (by rw [complexDet_swap c b]; linarith only [hnonpos.2])
      (by rw [complexDet_swap b a]; linarith only [hnonpos.1])
    exact ho.not_swap hrev.rotate.rotate
  have hn₁ := hnot ha hb hc h
  have hn₂ := hnot hb hc ha h.rotate
  have hn₃ := hnot hc ha hb h.rotate.rotate
  by_cases hAB : 0 < complexDet a b <;>
    by_cases hBC : 0 < complexDet b c <;> by_cases hCA : 0 < complexDet c a
  all_goals first
    | exact Or.inl ⟨hAB, hBC⟩
    | exact Or.inr (Or.inl ⟨hBC, hCA⟩)
    | exact Or.inr (Or.inr ⟨hCA, hAB⟩)
    | exact False.elim (hn₁ ⟨le_of_not_gt hAB, le_of_not_gt hBC⟩)
    | exact False.elim (hn₂ ⟨le_of_not_gt hBC, le_of_not_gt hCA⟩)
    | exact False.elim (hn₃ ⟨le_of_not_gt hCA, le_of_not_gt hAB⟩)

theorem complexDet_smul (r s : ℝ) (a b : ℂ) :
    complexDet (r • a) (s • b) = r * s * complexDet a b := by
  simp only [complexDet, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

theorem contact_det_product_nonneg {μ : PlaneNorm} {r s : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s) {u v : Plane}
    (hu : u ∈ contactArc μ r) (hv : v ∈ contactArc μ s) :
    0 ≤ complexDet (slopeNormal r) (slopeNormal s) *
      complexDet (planeToComplex u) (planeToComplex v) := by
  have hrv : |r v| ≤ μ.1 v := Convex.abs_le_of_le (Convex.IsSupporting.le μ.2 hr) v
  have hsu : |s u| ≤ μ.1 u := Convex.abs_le_of_le (Convex.IsSupporting.le μ.2 hs) u
  have hprod : r v * s u ≤ μ.1 v * μ.1 u := by
    calc
      r v * s u ≤ |r v * s u| := le_abs_self _
      _ = |r v| * |s u| := abs_mul _ _
      _ ≤ μ.1 v * μ.1 u := mul_le_mul hrv hsu (abs_nonneg _) (apply_nonneg _ _)
  have hid : complexDet (slopeNormal r) (slopeNormal s) *
      complexDet (planeToComplex u) (planeToComplex v) = r u * s v - r v * s u := by
    rw [functional_apply_eq_slopeNormal r u, functional_apply_eq_slopeNormal s v,
      functional_apply_eq_slopeNormal r v, functional_apply_eq_slopeNormal s u]
    dsimp only [complexDet, planeToComplex]
    ring
  rw [hid, ← hu.2, ← hv.2]
  linarith

theorem subsingleton_contactArc_inter {μ : PlaneNorm} {r s : Plane →L[ℝ] ℝ}
    (hne : r ≠ s) : (contactArc μ r ∩ contactArc μ s).Subsingleton := by
  intro u hu v hv
  by_contra huv
  have hdet := Convex.det_ne_zero_of_mem_contactArc μ.2 hu.1 hv.1 huv
  apply hne
  have hdu : r u = s u := hu.1.2.symm.trans hu.2.2
  have hdv : r v = s v := hv.1.2.symm.trans hv.2.2
  rw [functional_apply_eq_slopeNormal r u, functional_apply_eq_slopeNormal s u] at hdu
  rw [functional_apply_eq_slopeNormal r v, functional_apply_eq_slopeNormal s v] at hdv
  have h₀ : (slopeNormal r).re = (slopeNormal s).re := by
    have hmul : Convex.det u v * ((slopeNormal r).re - (slopeNormal s).re) = 0 := by
      dsimp only [Convex.det]
      linear_combination v 1 * hdu - u 1 * hdv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdet)
  have h₁ : (slopeNormal r).im = (slopeNormal s).im := by
    have hmul : Convex.det u v * ((slopeNormal r).im - (slopeNormal s).im) = 0 := by
      dsimp only [Convex.det]
      linear_combination u 0 * hdv - v 0 * hdu
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdet)
  exact slopeNormal_injective (Complex.ext h₀ h₁)

end AhlbergHoffman.A2.PartA
