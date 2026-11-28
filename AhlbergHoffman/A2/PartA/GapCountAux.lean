/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Infra.Convex.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Rat.Encodable

import Mathlib.Analysis.Complex.Arg

/-!
# Countability of gaps in a set of supporting slopes

The circular order on the normal directions lets one assign a rational angle to every open gap.
The support normalization makes the two endpoint arguments determine the endpoint functionals.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

noncomputable def slopeComplex (r : Plane →L[ℝ] ℝ) : ℂ :=
  ⟨r (toPlane (1, 0)), r (toPlane (0, 1))⟩

theorem slope_apply_decomp (r : Plane →L[ℝ] ℝ) (x : Plane) :
    r x = x 0 * r (toPlane (1, 0)) + x 1 * r (toPlane (0, 1)) := by
  have he0 : Convex.e0 = toPlane (1, 0) := by
    rw [Convex.eq_iff]
    simp [Convex.e0, toPlane]
  have he1 : Convex.e1 = toPlane (0, 1) := by
    rw [Convex.eq_iff]
    simp [Convex.e1, toPlane]
  calc
    r x = r (x 0 • Convex.e0 + x 1 • Convex.e1) := by rw [← Convex.decomp x]
    _ = x 0 * r (toPlane (1, 0)) + x 1 * r (toPlane (0, 1)) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he0, he1]

theorem slopeComplex_ne_zero_of_ne_zero {r : Plane →L[ℝ] ℝ} (hr : r ≠ 0) :
    slopeComplex r ≠ 0 := by
  intro h
  apply hr
  have h0 : r (toPlane (1, 0)) = 0 := by
    have := congrArg Complex.re h
    simpa [slopeComplex] using this
  have h1 : r (toPlane (0, 1)) = 0 := by
    have := congrArg Complex.im h
    simpa [slopeComplex] using this
  ext x
  have hx : r x = 0 := by
    rw [slope_apply_decomp]
    rw [h0, h1]
    ring
  simpa using hx

theorem isSupporting_ne_zero_slopeComplex {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) : slopeComplex r ≠ 0 := by
  apply slopeComplex_ne_zero_of_ne_zero
  intro hzero
  obtain ⟨p, -, hp, -⟩ := hr
  rw [hzero] at hp
  simp at hp

theorem eq_of_slopeComplex_arg_eq {μ : PlaneNorm} {r s : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s)
    (harg : (slopeComplex r).arg = (slopeComplex s).arg) : r = s := by
  have hrz := isSupporting_ne_zero_slopeComplex hr
  have hsz := isSupporting_ne_zero_slopeComplex hs
  have hrn : ‖slopeComplex r‖ ≠ 0 := norm_ne_zero_iff.2 hrz
  have hsn : ‖slopeComplex s‖ ≠ 0 := norm_ne_zero_iff.2 hsz
  have hray : SameRay ℝ (slopeComplex r) (slopeComplex s) :=
    Complex.sameRay_of_arg_eq harg
  let c : ℝ := ‖slopeComplex s‖ / ‖slopeComplex r‖
  have hcpos : 0 < c := div_pos (norm_pos_iff.2 hsz) (norm_pos_iff.2 hrz)
  have hcoeff := hray.norm_smul_eq
  have hc0 : s (toPlane (1, 0)) = c * r (toPlane (1, 0)) := by
    have h := congrArg Complex.re hcoeff
    simp only [Complex.smul_re, slopeComplex, smul_eq_mul] at h
    change ‖slopeComplex r‖ * s (toPlane (1, 0)) =
      ‖slopeComplex s‖ * r (toPlane (1, 0)) at h
    dsimp [c]
    field_simp [hrn]
    nlinarith [h]
  have hc1 : s (toPlane (0, 1)) = c * r (toPlane (0, 1)) := by
    have h := congrArg Complex.im hcoeff
    simp only [Complex.smul_im, slopeComplex, smul_eq_mul] at h
    change ‖slopeComplex r‖ * s (toPlane (0, 1)) =
      ‖slopeComplex s‖ * r (toPlane (0, 1)) at h
    dsimp [c]
    field_simp [hrn]
    nlinarith [h]
  have hscale : s = c • r := by
    ext x
    have hsx := slope_apply_decomp s x
    have hrx := slope_apply_decomp r x
    calc
      s x = x 0 * s (toPlane (1, 0)) + x 1 * s (toPlane (0, 1)) := hsx
      _ = c * (x 0 * r (toPlane (1, 0)) + x 1 * r (toPlane (0, 1))) := by
        rw [hc0, hc1]
        ring
      _ = c * r x := by rw [hrx]
      _ = (c • r) x := by simp [smul_apply, smul_eq_mul]
  obtain ⟨p, hp, hrp, hrl⟩ := hr
  obtain ⟨p', hp', hsp', hsl⟩ := hs
  have hc_le : c ≤ 1 := by
    have := hsl p hp.le
    rw [hscale, smul_apply, smul_eq_mul, hrp] at this
    linarith
  have hc_ge : 1 ≤ c := by
    have hprod : c * r p' = 1 := by
      have := congrArg (fun f : Plane →L[ℝ] ℝ => f p') hscale
      simpa [smul_apply, smul_eq_mul, hsp'] using this.symm
    have hbound := hrl p' hp'.le
    calc
      1 = c * r p' := hprod.symm
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hbound hcpos.le
      _ = c := by ring
  have hc : c = 1 := le_antisymm hc_le hc_ge
  ext x
  have := congrArg (fun f : Plane →L[ℝ] ℝ => f x) hscale
  simpa [hc, smul_apply, smul_eq_mul] using this.symm

def cyclicAngle (x y z : ℝ) : Prop :=
  (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)

noncomputable def cutAngle (q x : ℝ) : ℝ :=
  if q ≤ x then x - q else x - q + 2 * Real.pi

theorem cutAngle_mem {q x : ℝ} (hq : q ∈ Ioc (-Real.pi) Real.pi)
    (hx : x ∈ Ioc (-Real.pi) Real.pi) : cutAngle q x ∈ Ico 0 (2 * Real.pi) := by
  by_cases hqx : q ≤ x
  · unfold cutAngle
    rw [ite_eq_left hqx]
    constructor
    · exact sub_nonneg.mpr hqx
    · linarith [hq.1, hx.2]
  · have hxq : x < q := lt_of_not_ge hqx
    unfold cutAngle
    rw [ite_eq_right hqx]
    constructor
    · linarith [hq.2, hx.1]
    · linarith

theorem cutAngle_lt_iff {q x y : ℝ}
    (hx : x ∈ Ioc (-Real.pi) Real.pi) (hy : y ∈ Ioc (-Real.pi) Real.pi) :
    cutAngle q x < cutAngle q y ↔
      (q ≤ x ∧ y < q) ∨ ((q ≤ x ↔ q ≤ y) ∧ x < y) := by
  by_cases hqx : q ≤ x <;> by_cases hqy : q ≤ y
  · simp [cutAngle, hqx, hqy]
  · have hyq : y < q := lt_of_not_ge hqy
    have hlt : x - q < y - q + 2 * Real.pi := by
      linarith [hx.2, hy.1]
    simp [cutAngle, hqx, hqy, hyq, hlt]
  · have hxq : x < q := lt_of_not_ge hqx
    have hnot : ¬ (x - q + 2 * Real.pi < y - q) := by
      intro hlt
      linarith [hx.1, hy.2]
    simp [cutAngle, hqx, hqy, hnot]
  · have hxq : x < q := lt_of_not_ge hqx
    have hyq : y < q := lt_of_not_ge hqy
    simp [cutAngle, hqx, hqy, hyq]

theorem cutAngle_lt_of_cyclicGap {q a b : ℝ}
    (ha : a ∈ Ioc (-Real.pi) Real.pi)
    (hb : b ∈ Ioc (-Real.pi) Real.pi) (hgap : cyclicAngle a q b) :
    cutAngle q b < cutAngle q a := by
  have hcut := (cutAngle_lt_iff (q := q) hb ha)
  rcases hgap with ⟨haq, hqb⟩ | ⟨hqb, hba⟩ | ⟨hba, haq⟩
  · exact hcut.2 (Or.inl ⟨hqb.le, haq⟩)
  · have hqa : q ≤ a := le_trans hqb.le hba.le
    exact hcut.2 (Or.inr ⟨⟨fun _ => hqa, fun _ => hqb.le⟩, hba⟩)
  · have hqb' : ¬ q ≤ b := not_le_of_gt (lt_trans hba haq)
    have hqa' : ¬ q ≤ a := not_le_of_gt haq
    exact hcut.2 (Or.inr ⟨⟨fun h => (hqb' h).elim, fun h => (hqa' h).elim⟩, hba⟩)

theorem cyclicAngle_of_cut_lt_left {q a b r : ℝ}
    (hb : b ∈ Ioc (-Real.pi) Real.pi) (hr : r ∈ Ioc (-Real.pi) Real.pi)
    (hgap : cyclicAngle a q b) (h : cutAngle q r < cutAngle q b) :
    cyclicAngle a r b := by
  have hcut := (cutAngle_lt_iff (q := q) hr hb).1 h
  rcases hgap with ⟨haq, hqb⟩ | ⟨hqb, hba⟩ | ⟨hba, haq⟩
  · rcases hcut with ⟨hqr, hbq⟩ | ⟨hside, hrb⟩
    · linarith
    · have hqr : q ≤ r := hside.2 hqb.le
      exact Or.inl ⟨by linarith, hrb⟩
  · rcases hcut with ⟨hqr, hbq⟩ | ⟨hside, hrb⟩
    · linarith
    · have hqr : q ≤ r := hside.2 hqb.le
      exact Or.inr (Or.inl ⟨hrb, hba⟩)
  · rcases hcut with ⟨hqr, hbq⟩ | ⟨hside, hrb⟩
    · exact Or.inr (Or.inr ⟨hba, by linarith⟩)
    · exact Or.inr (Or.inl ⟨hrb, hba⟩)

theorem cyclicAngle_of_cut_lt_right {q a b r : ℝ}
    (ha : a ∈ Ioc (-Real.pi) Real.pi)
    (hr : r ∈ Ioc (-Real.pi) Real.pi)
    (hgap : cyclicAngle a q b) (h : cutAngle q a < cutAngle q r) :
    cyclicAngle a r b := by
  have hcut := (cutAngle_lt_iff (q := q) ha hr).1 h
  rcases hgap with ⟨haq, hqb⟩ | ⟨hqb, hba⟩ | ⟨hba, haq⟩
  · rcases hcut with ⟨hqa, hrq⟩ | ⟨hside, har⟩
    · linarith
    · have hrq : ¬ q ≤ r := fun hqr => (not_le_of_gt haq) (hside.mpr hqr)
      have hrq' : r < q := lt_of_not_ge hrq
      exact Or.inl ⟨har, by linarith⟩
  · rcases hcut with ⟨hqa, hrq⟩ | ⟨hside, har⟩
    · exact Or.inr (Or.inl ⟨by linarith, hba⟩)
    · exact Or.inr (Or.inr ⟨hba, har⟩)
  · rcases hcut with ⟨hqa, hrq⟩ | ⟨hside, har⟩
    · linarith
    · exact Or.inr (Or.inr ⟨hba, har⟩)

theorem cyclic_gap_bounds {q a b r : ℝ}
    (ha : a ∈ Ioc (-Real.pi) Real.pi) (hb : b ∈ Ioc (-Real.pi) Real.pi)
    (hr : r ∈ Ioc (-Real.pi) Real.pi) (hgap : cyclicAngle a q b)
    (hnot : ¬ cyclicAngle a r b) :
    cutAngle q b ≤ cutAngle q r ∧ cutAngle q r ≤ cutAngle q a := by
  have hba := cutAngle_lt_of_cyclicGap ha hb hgap
  have hnotleft : ¬ cutAngle q r < cutAngle q b := by
    intro h
    exact hnot (cyclicAngle_of_cut_lt_left hb hr hgap h)
  have hnotright : ¬ cutAngle q a < cutAngle q r := by
    intro h
    exact hnot (cyclicAngle_of_cut_lt_right ha hr hgap h)
  exact ⟨le_of_not_gt hnotleft, le_of_not_gt hnotright⟩

theorem cyclic_gap_endpoints_eq {q a b c d : ℝ}
    (ha : a ∈ Ioc (-Real.pi) Real.pi)
    (hb : b ∈ Ioc (-Real.pi) Real.pi) (hc : c ∈ Ioc (-Real.pi) Real.pi)
    (hd : d ∈ Ioc (-Real.pi) Real.pi) (h1 : cyclicAngle a q b)
    (h2 : cyclicAngle c q d) (h1c : ¬ cyclicAngle a c b) (h1d : ¬ cyclicAngle a d b)
    (h2a : ¬ cyclicAngle c a d) (h2b : ¬ cyclicAngle c b d) : a = c ∧ b = d := by
  have hbc := cyclic_gap_bounds ha hb hc h1 h1c
  have hbd := cyclic_gap_bounds ha hb hd h1 h1d
  have had := cyclic_gap_bounds hc hd ha h2 h2a
  have hba := cyclic_gap_bounds hc hd hb h2 h2b
  have heqB : cutAngle q b = cutAngle q d := le_antisymm hbd.1 hba.1
  have heqA : cutAngle q a = cutAngle q c := le_antisymm had.2 hbc.2
  have hcutinj : ∀ {x y : ℝ}, x ∈ Ioc (-Real.pi) Real.pi → y ∈ Ioc (-Real.pi) Real.pi →
      cutAngle q x = cutAngle q y → x = y := by
    intro x y hx' hy' hxy
    by_cases hqx : q ≤ x <;> by_cases hqy : q ≤ y
    · simpa [cutAngle, hqx, hqy] using hxy
    · simp [cutAngle, hqx, hqy] at hxy
      linarith [hx'.2, hy'.1, Real.pi_pos]
    · simp [cutAngle, hqx, hqy] at hxy
      linarith [hx'.1, hy'.2, Real.pi_pos]
    · simpa [cutAngle, hqx, hqy] using hxy
  exact ⟨hcutinj ha hc heqA, hcutinj hb hd heqB⟩

theorem exists_rat_cyclicAngle {a b : ℝ} (ha : a ∈ Ioc (-Real.pi) Real.pi)
    (hb : b ∈ Ioc (-Real.pi) Real.pi) (hne : a ≠ b) :
    ∃ q : ℚ, (q : ℝ) ∈ Ioc (-Real.pi) Real.pi ∧ cyclicAngle a (q : ℝ) b := by
  rcases lt_trichotomy a b with hab | heq | hba
  · obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
    exact ⟨q, ⟨lt_trans ha.1 haq, (lt_of_lt_of_le hqb hb.2).le⟩, Or.inl ⟨haq, hqb⟩⟩
  · exact (hne heq).elim
  · by_cases hap : a < Real.pi
    · obtain ⟨q, haq, hqπ⟩ := exists_rat_btwn hap
      exact ⟨q, ⟨lt_trans ha.1 haq, hqπ.le⟩, Or.inr (Or.inr ⟨hba, haq⟩)⟩
    · obtain ⟨q, hπq, hqb⟩ := exists_rat_btwn hb.1
      exact ⟨q, ⟨hπq, (lt_of_lt_of_le hqb hb.2).le⟩, Or.inr (Or.inl ⟨hqb, hba⟩)⟩

theorem slopeCCW_iff_cyclicAngle {a r b : Plane →L[ℝ] ℝ}
    (ha : slopeComplex a ≠ 0) (hr : slopeComplex r ≠ 0) (hb : slopeComplex b ≠ 0) :
    AhlbergHoffman.A2.SlopeCCW a r b ↔
      cyclicAngle (slopeComplex a).arg (slopeComplex r).arg (slopeComplex b).arg := by
  unfold AhlbergHoffman.A2.SlopeCCW AhlbergHoffman.A2.ArgCCW
  simp only [slopeComplex] at ha hr hb ⊢
  simp [ha, hr, hb, cyclicAngle]

theorem exists_rat_for_gap (D : Set (Plane →L[ℝ] ℝ)) (μ : PlaneNorm)
    (hD : ∀ r ∈ D, IsSupporting μ r)
    (g : {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) | IsGap D ab.1 ab.2}) :
    ∃ q : ℚ, (q : ℝ) ∈ Ioc (-Real.pi) Real.pi ∧
      cyclicAngle (slopeComplex g.1.1).arg (q : ℝ) (slopeComplex g.1.2).arg := by
  have hA := hD g.1.1 g.2.1
  have hB := hD g.1.2 g.2.2.1
  have hArgA : (slopeComplex g.1.1).arg ∈ Ioc (-Real.pi) Real.pi :=
    Complex.arg_mem_Ioc _
  have hArgB : (slopeComplex g.1.2).arg ∈ Ioc (-Real.pi) Real.pi :=
    Complex.arg_mem_Ioc _
  have hne : (slopeComplex g.1.1).arg ≠ (slopeComplex g.1.2).arg := by
    intro heq
    exact g.2.2.2.1 (eq_of_slopeComplex_arg_eq hA hB heq)
  exact exists_rat_cyclicAngle hArgA hArgB hne

noncomputable def gapRational (D : Set (Plane →L[ℝ] ℝ)) (μ : PlaneNorm)
    (hD : ∀ r ∈ D, IsSupporting μ r)
    (g : {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) | IsGap D ab.1 ab.2}) : ℚ :=
  Classical.choose (exists_rat_for_gap D μ hD g)

theorem gapRational_spec (D : Set (Plane →L[ℝ] ℝ)) (μ : PlaneNorm)
    (hD : ∀ r ∈ D, IsSupporting μ r)
    (g : {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) | IsGap D ab.1 ab.2}) :
    cyclicAngle (slopeComplex g.1.1).arg (gapRational D μ hD g : ℝ)
      (slopeComplex g.1.2).arg := by
  exact (Classical.choose_spec (exists_rat_for_gap D μ hD g)).2

theorem gapRational_mem (D : Set (Plane →L[ℝ] ℝ)) (μ : PlaneNorm)
    (hD : ∀ r ∈ D, IsSupporting μ r)
    (g : {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) | IsGap D ab.1 ab.2}) :
    (gapRational D μ hD g : ℝ) ∈ Ioc (-Real.pi) Real.pi := by
  exact (Classical.choose_spec (exists_rat_for_gap D μ hD g)).1

theorem countable_isGap_of_supporting (D : Set (Plane →L[ℝ] ℝ))
    (μ : PlaneNorm) (hD : ∀ r ∈ D, IsSupporting μ r) :
    {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) | IsGap D ab.1 ab.2}.Countable := by
  classical
  let G := {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) | IsGap D ab.1 ab.2}
  let f : G → ℚ := fun g => gapRational D μ hD g
  have hf : Function.Injective f := by
    intro x y hxy
    rcases x with ⟨⟨a, b⟩, hgap⟩
    rcases y with ⟨⟨c, d⟩, hgap'⟩
    change gapRational D μ hD ⟨(a, b), hgap⟩ =
      gapRational D μ hD ⟨(c, d), hgap'⟩ at hxy
    have hqa : (slopeComplex a).arg ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
    have hqb : (slopeComplex b).arg ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
    have hqc : (slopeComplex c).arg ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
    have hqd : (slopeComplex d).arg ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
    have hA : IsSupporting μ a := hD a hgap.1
    have hB : IsSupporting μ b := hD b hgap.2.1
    have hC : IsSupporting μ c := hD c hgap'.1
    have hD' : IsSupporting μ d := hD d hgap'.2.1
    have h1 : cyclicAngle (slopeComplex a).arg
        ((gapRational D μ hD ⟨(a, b), hgap⟩ : ℚ) : ℝ) (slopeComplex b).arg := by
      exact gapRational_spec D μ hD ⟨(a, b), hgap⟩
    have h2 : cyclicAngle (slopeComplex c).arg
        ((gapRational D μ hD ⟨(c, d), hgap'⟩ : ℚ) : ℝ) (slopeComplex d).arg := by
      exact gapRational_spec D μ hD ⟨(c, d), hgap'⟩
    rw [← hxy] at h2
    have h1c : ¬ cyclicAngle (slopeComplex a).arg (slopeComplex c).arg (slopeComplex b).arg := by
      intro hcyc
      have hs := (slopeCCW_iff_cyclicAngle (isSupporting_ne_zero_slopeComplex hA)
        (isSupporting_ne_zero_slopeComplex hC) (isSupporting_ne_zero_slopeComplex hB)).2 hcyc
      exact hgap.2.2.2 c hgap'.1 hs
    have h1d : ¬ cyclicAngle (slopeComplex a).arg (slopeComplex d).arg (slopeComplex b).arg := by
      intro hcyc
      have hs := (slopeCCW_iff_cyclicAngle (isSupporting_ne_zero_slopeComplex hA)
        (isSupporting_ne_zero_slopeComplex hD') (isSupporting_ne_zero_slopeComplex hB)).2 hcyc
      exact hgap.2.2.2 d hgap'.2.1 hs
    have h2a : ¬ cyclicAngle (slopeComplex c).arg (slopeComplex a).arg (slopeComplex d).arg := by
      intro hcyc
      have hs := (slopeCCW_iff_cyclicAngle (isSupporting_ne_zero_slopeComplex hC)
        (isSupporting_ne_zero_slopeComplex hA) (isSupporting_ne_zero_slopeComplex hD')).2 hcyc
      exact hgap'.2.2.2 a hgap.1 hs
    have h2b : ¬ cyclicAngle (slopeComplex c).arg (slopeComplex b).arg (slopeComplex d).arg := by
      intro hcyc
      have hs := (slopeCCW_iff_cyclicAngle (isSupporting_ne_zero_slopeComplex hC)
        (isSupporting_ne_zero_slopeComplex hB) (isSupporting_ne_zero_slopeComplex hD')).2 hcyc
      exact hgap'.2.2.2 b hgap.2.1 hs
    obtain ⟨heqa, heqb⟩ := cyclic_gap_endpoints_eq
      (q := ((gapRational D μ hD ⟨(a, b), hgap⟩ : ℚ) : ℝ))
      hqa hqb hqc hqd h1 h2
      h1c h1d h2a h2b
    have heqa' : a = c := eq_of_slopeComplex_arg_eq hA hC heqa
    have heqb' : b = d := eq_of_slopeComplex_arg_eq hB hD' heqb
    apply Subtype.ext
    exact Prod.ext heqa' heqb'
  exact hf.countable

end AhlbergHoffman.A2.PartA
