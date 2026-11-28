/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Infra.Convex.Circle
public import AhlbergHoffman.A2.PartC.WedgeAux.InnerConeAngles
public import AhlbergHoffman.A2.PartC.MidpointAux.AngleOrder
public import Mathlib.Analysis.Convex.KreinMilman

/-! # Geometry of supporting functionals at a corner -/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

/-- The transverse coordinate of a supporting functional on the affine line of supports at `p`. -/
noncomputable def cornerSupportParam (p : Plane) (r : Plane →L[ℝ] ℝ) : ℝ := r (planeRot p)

/-- The complex normal that defines the counterclockwise order of functionals. -/
noncomputable def slopeNormal (r : Plane →L[ℝ] ℝ) : ℂ :=
  ⟨r (toPlane (1, 0)), r (toPlane (0, 1))⟩

/-- The two evaluations of a functional in the positively oriented frame `q, planeRot q`. -/
noncomputable def supportFrame (q : Plane) (r : Plane →L[ℝ] ℝ) : ℂ := ⟨r q, r (planeRot q)⟩

noncomputable def supportFrameSlope (q : Plane) (r : Plane →L[ℝ] ℝ) : ℝ :=
  r (planeRot q) / r q

theorem supportFrame_eq_rotated_slopeNormal (q : Plane) (r : Plane →L[ℝ] ℝ) :
    supportFrame q r = star (InnerCone.complexOfPlane q) * slopeNormal r := by
  have hq : q = q 0 • toPlane (1, 0) + q 1 • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  have hrot : planeRot q = (-q 1) • toPlane (1, 0) + q 0 • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [planeRot, toPlane]
  have hqval : r q = q 0 * r (toPlane (1, 0)) + q 1 * r (toPlane (0, 1)) := by
    rw [hq, map_add, map_smul, map_smul]
    simp [smul_eq_mul, toPlane]
  have hrotval : r (planeRot q) = -q 1 * r (toPlane (1, 0)) +
      q 0 * r (toPlane (0, 1)) := by
    rw [hrot, map_add, map_smul, map_smul]
    simp [smul_eq_mul, toPlane]
  apply Complex.ext
  · simp [supportFrame, slopeNormal, InnerCone.complexOfPlane_apply,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, hqval, hrotval, toPlane]
  · simp [supportFrame, slopeNormal, InnerCone.complexOfPlane_apply,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, hqval, hrotval, toPlane]
    all_goals ring

/-- The oriented area in the frame `q, planeRot q` is the usual determinant multiplied by
the positive squared length of `q`. -/
theorem supportFrame_det_eq (q : Plane) (r s : Plane →L[ℝ] ℝ) :
    r q * s (planeRot q) - s q * r (planeRot q) =
      (q 0 ^ 2 + q 1 ^ 2) *
        (r (toPlane (1, 0)) * s (toPlane (0, 1)) -
          r (toPlane (0, 1)) * s (toPlane (1, 0))) := by
  have hq : q = q 0 • toPlane (1, 0) + q 1 • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  have hrot : planeRot q = (-q 1) • toPlane (1, 0) + q 0 • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [planeRot, toPlane]
  have hrq : r q = q 0 * r (toPlane (1, 0)) + q 1 * r (toPlane (0, 1)) := by
    rw [hq, map_add, map_smul, map_smul]
    simp [smul_eq_mul, toPlane]
  have hsq : s q = q 0 * s (toPlane (1, 0)) + q 1 * s (toPlane (0, 1)) := by
    rw [hq, map_add, map_smul, map_smul]
    simp [smul_eq_mul, toPlane]
  have hrr : r (planeRot q) = -q 1 * r (toPlane (1, 0)) + q 0 * r (toPlane (0, 1)) := by
    rw [hrot, map_add, map_smul, map_smul]
    simp [smul_eq_mul, toPlane]
  have hsr : s (planeRot q) = -q 1 * s (toPlane (1, 0)) + q 0 * s (toPlane (0, 1)) := by
    rw [hrot, map_add, map_smul, map_smul]
    simp [smul_eq_mul, toPlane]
  rw [hrq, hsq, hrr, hsr]
  ring

/-- A supporting functional takes a value at least `-1` on the unit sphere, with equality exactly
when its negative supports at that point. -/
theorem supportSet_pairing_gt_neg_one {μ : PlaneNorm} {p q : Plane}
    {r : Plane →L[ℝ] ℝ} (hr : r ∈ supportSet μ p) (hq : μ.1 q = 1)
    (hnot : -r ∉ supportSet μ q) : -1 < r q := by
  rcases hr.1 with ⟨p₀, hp₀, hrp₀, hrle⟩
  have hqball : μ.1 (-q) ≤ 1 := by simpa using hq.le
  have hbound : -r q ≤ 1 := by
    have h := hrle (-q) hqball
    simpa using h
  by_contra h
  have heq : r q = -1 := by linarith
  have hneg : IsSupporting μ (-r) := by
    refine ⟨-p₀, ?_, ?_, ?_⟩
    · simpa using hp₀
    · simp [hrp₀]
    · intro z hz
      have hz' : μ.1 (-z) ≤ 1 := by simpa using hz
      have h := hrle (-z) hz'
      simpa using h
  have hmem : -r ∈ supportSet μ q := by
    refine ⟨hneg, ?_⟩
    change -r q = 1
    rw [heq]
    norm_num
  exact hnot hmem

/-- In a positive half-plane chart, the normal slope determines a supporting functional. -/
theorem support_ratio_injective {μ : PlaneNorm} {q : Plane}
    (hq : q ≠ 0) {r s : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s)
    (hrq : 0 < r q) (hsq : 0 < s q)
    (hEq : r (planeRot q) / r q = s (planeRot q) / s q) : r = s := by
  let c : ℝ := r q / s q
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hcross : r (planeRot q) * s q = s (planeRot q) * r q :=
    (div_eq_div_iff (ne_of_gt hrq) (ne_of_gt hsq)).mp hEq
  have hreal : r q = c * s q := by
    dsimp [c]
    field_simp [ne_of_gt hsq]
  have himag : r (planeRot q) = c * s (planeRot q) := by
    dsimp [c]
    field_simp [ne_of_gt hsq]
    linarith only [hcross]
  have hframe : supportFrame q r = (c : ℂ) * supportFrame q s := by
    apply Complex.ext
    · simpa [supportFrame, Complex.mul_re, Complex.mul_im] using hreal
    · simpa [supportFrame, Complex.mul_re, Complex.mul_im] using himag
  have hqC : InnerCone.complexOfPlane q ≠ 0 := by
    intro hz
    apply hq
    exact InnerCone.complexOfPlane.injective (by simpa using hz)
  have hk : star (InnerCone.complexOfPlane q) ≠ 0 := by simpa using hqC
  have hnorm : slopeNormal r = (c : ℂ) * slopeNormal s := by
    apply mul_left_cancel₀ hk
    calc
      star (InnerCone.complexOfPlane q) * slopeNormal r = supportFrame q r :=
        (supportFrame_eq_rotated_slopeNormal q r).symm
      _ = (c : ℂ) * supportFrame q s := hframe
      _ = star (InnerCone.complexOfPlane q) * ((c : ℂ) * slopeNormal s) := by
        rw [supportFrame_eq_rotated_slopeNormal]
        ring
  have h₀ : r (toPlane (1, 0)) = c * s (toPlane (1, 0)) := by
    have he := congrArg Complex.re hnorm
    simpa [slopeNormal] using he
  have h₁ : r (toPlane (0, 1)) = c * s (toPlane (0, 1)) := by
    have he := congrArg Complex.im hnorm
    simpa [slopeNormal] using he
  have hscale : r = c • s := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : x = x 0 • toPlane (1, 0) + x 1 • toPlane (0, 1) := by
      ext i
      fin_cases i <;> simp [toPlane]
    rw [hx, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h₀, h₁]
    simp [smul_eq_mul]
  obtain ⟨pr, hpr, hrpr, hrle⟩ := hr
  obtain ⟨ps, hps, hsps, hsle⟩ := hs
  have hc_le : c ≤ 1 := by
    have h := hrle ps (le_of_eq hps)
    rw [hscale] at h
    simpa [hsps, smul_eq_mul] using h
  have hc_ge : 1 ≤ c := by
    have hsupper : s pr ≤ 1 := hsle pr (le_of_eq hpr)
    have hscalePr := congrArg (fun f : Plane →L[ℝ] ℝ => f pr) hscale
    have hrvalue : c * s pr = 1 := by
      simpa [smul_eq_mul, hrpr] using hscalePr.symm
    have hrecip : s pr = 1 / c := by
      rw [eq_div_iff hcpos.ne']
      linarith only [hrvalue]
    have hc_inv : 1 / c ≤ 1 := by
      rw [← hrecip]
      exact hsupper
    exact (div_le_one hcpos).mp hc_inv
  have hc : c = 1 := le_antisymm hc_le hc_ge
  rw [hc] at hscale
  simpa using hscale

/-- The order of supports along a corner is preserved in every positive half-plane chart. -/
theorem corner_supportFrameSlope_order {μ : PlaneNorm} {p q : Plane}
    (hp : μ.1 p = 1) (hq : q ≠ 0) {r s : Plane →L[ℝ] ℝ}
    (hr : r ∈ supportSet μ p) (hs : s ∈ supportSet μ p)
    (hparam : cornerSupportParam p r < cornerSupportParam p s)
    (hrq : 0 < r q) (hsq : 0 < s q) :
    supportFrameSlope q r < supportFrameSlope q s := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h] at hp
    simp at hp
  have hpcoord : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hp0
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have hpSq : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    rcases hpcoord with h0 | h1
    · have hpos : 0 < p 0 ^ 2 := sq_pos_of_ne_zero h0
      exact add_pos_of_pos_of_nonneg hpos (sq_nonneg _)
    · have hpos : 0 < p 1 ^ 2 := sq_pos_of_ne_zero h1
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) hpos
  have hparam' : 0 < s (planeRot p) - r (planeRot p) := by
    simpa [cornerSupportParam] using hparam
  have hframeP := supportFrame_det_eq p r s
  have hdetP : 0 <
      r (toPlane (1, 0)) * s (toPlane (0, 1)) -
        r (toPlane (0, 1)) * s (toPlane (1, 0)) := by
    have hframe : 0 < r p * s (planeRot p) - s p * r (planeRot p) := by
      rw [hr.2, hs.2]
      simpa [cornerSupportParam] using hparam
    rw [hframeP] at hframe
    exact (mul_pos_iff_of_pos_left hpSq).mp hframe
  have hframeQ := supportFrame_det_eq q r s
  have hqcoord : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hq
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have hqSq : 0 < q 0 ^ 2 + q 1 ^ 2 := by
    rcases hqcoord with h0 | h1
    · have hpos : 0 < q 0 ^ 2 := sq_pos_of_ne_zero h0
      exact add_pos_of_pos_of_nonneg hpos (sq_nonneg _)
    · have hpos : 0 < q 1 ^ 2 := sq_pos_of_ne_zero h1
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) hpos
  have hframe : 0 < r q * s (planeRot q) - s q * r (planeRot q) := by
    rw [hframeQ]
    exact mul_pos hqSq hdetP
  have hratio : r (planeRot q) / r q < s (planeRot q) / s q := by
    rw [div_lt_div_iff₀ hrq hsq]
    linarith only [hframe]
  simpa [supportFrameSlope] using hratio

private theorem weighted_ratio_bounds {a b x y u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) (hy : 0 < y)
    (hden : 0 < a * x + b * y) :
    min (u / x) (v / y) ≤ (a * u + b * v) / (a * x + b * y) ∧
      (a * u + b * v) / (a * x + b * y) ≤ max (u / x) (v / y) := by
  have hA : 0 ≤ a * x := mul_nonneg ha hx.le
  have hB : 0 ≤ b * y := mul_nonneg hb hy.le
  have hnum : a * x * (u / x) + b * y * (v / y) = a * u + b * v := by
    field_simp [ne_of_gt hx, ne_of_gt hy]
  have hlo : (a * x + b * y) * min (u / x) (v / y) ≤ a * u + b * v := by
    calc
      (a * x + b * y) * min (u / x) (v / y) =
          a * x * min (u / x) (v / y) + b * y * min (u / x) (v / y) := by rw [add_mul]
      _ ≤ a * x * (u / x) + b * y * (v / y) := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hA)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hB)
      _ = a * u + b * v := hnum
  have hhi : a * u + b * v ≤ (a * x + b * y) * max (u / x) (v / y) := by
    calc
      a * u + b * v = a * x * (u / x) + b * y * (v / y) := hnum.symm
      _ ≤ a * x * max (u / x) (v / y) + b * y * max (u / x) (v / y) := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hA)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hB)
      _ = (a * x + b * y) * max (u / x) (v / y) := by rw [add_mul]
  constructor
  · rw [le_div_iff₀ hden]
    linarith only [hlo]
  · rw [div_le_iff₀ hden]
    linarith only [hhi]

/-- Under disjointness from the antipodal support set, all supporting normals at either corner
pair positively with the sum of the two boundary points. -/
theorem corner_support_pairing_pos {μ : PlaneNorm} {p q : Plane}
    (hp : μ.1 p = 1) (hq : μ.1 q = 1)
    (hdisj : ∀ r ∈ supportSet μ p, -r ∉ supportSet μ q) :
    (∀ r ∈ supportSet μ p, 0 < r (p + q)) ∧
      (∀ s ∈ supportSet μ q, 0 < s (p + q)) := by
  constructor
  · intro r hr
    have hlow := supportSet_pairing_gt_neg_one hr hq (hdisj r hr)
    have hpval : r p = 1 := hr.2
    have hadd : r (p + q) = r p + r q := by simp [map_add]
    rw [hadd, hpval]
    linarith
  · intro s hs
    have hnot : -s ∉ supportSet μ p := by
      intro hmem
      have := hdisj (-s) hmem
      apply this
      simpa using hs
    have hlow := supportSet_pairing_gt_neg_one hs hp hnot
    have hqval : s q = 1 := hs.2
    have hadd : s (p + q) = s p + s q := by simp [map_add]
    rw [hadd, hqval]
    linarith

/-- A positive half-plane chart orders supporting-function normals counterclockwise. -/
theorem slopeCCW_of_positive_frame_ratios {q : Plane} {r s t : Plane →L[ℝ] ℝ}
    (hq : q ≠ 0) (hr : 0 < r q) (hs : 0 < s q) (ht : 0 < t q)
    (hrs : r (planeRot q) / r q < s (planeRot q) / s q)
    (hst : s (planeRot q) / s q < t (planeRot q) / t q) : SlopeCCW r s t := by
  have hqC : InnerCone.complexOfPlane q ≠ 0 := by
    intro h
    apply hq
    exact InnerCone.complexOfPlane.injective (by simpa using h)
  have hk : star (InnerCone.complexOfPlane q) ≠ 0 := by
    simpa using hqC
  have hfr : 0 < (supportFrame q r).re := by simpa [supportFrame] using hr
  have hfs : 0 < (supportFrame q s).re := by simpa [supportFrame] using hs
  have hft : 0 < (supportFrame q t).re := by simpa [supportFrame] using ht
  have hratrs : (supportFrame q r).im / (supportFrame q r).re <
      (supportFrame q s).im / (supportFrame q s).re := by simpa [supportFrame] using hrs
  have hrathst : (supportFrame q s).im / (supportFrame q s).re <
      (supportFrame q t).im / (supportFrame q t).re := by simpa [supportFrame] using hst
  have hframe : ArgCCW (supportFrame q r) (supportFrame q s) (supportFrame q t) :=
    argCCW_of_positive_re_order hfr hfs hft hratrs hrathst
  have hnr : slopeNormal r ≠ 0 := by
    intro h
    have heq := supportFrame_eq_rotated_slopeNormal q r
    rw [h] at heq
    have hreal := congrArg Complex.re heq
    have : r q = 0 := by simpa [supportFrame] using hreal
    linarith
  have hns : slopeNormal s ≠ 0 := by
    intro h
    have heq := supportFrame_eq_rotated_slopeNormal q s
    rw [h] at heq
    have hreal := congrArg Complex.re heq
    have : s q = 0 := by simpa [supportFrame] using hreal
    linarith
  have hnt : slopeNormal t ≠ 0 := by
    intro h
    have heq := supportFrame_eq_rotated_slopeNormal q t
    rw [h] at heq
    have hreal := congrArg Complex.re heq
    have : t q = 0 := by simpa [supportFrame] using hreal
    linarith
  have hprod : ArgCCW
      (star (InnerCone.complexOfPlane q) * slopeNormal r)
      (star (InnerCone.complexOfPlane q) * slopeNormal s)
      (star (InnerCone.complexOfPlane q) * slopeNormal t) := by
    rw [← supportFrame_eq_rotated_slopeNormal q r,
      ← supportFrame_eq_rotated_slopeNormal q s,
      ← supportFrame_eq_rotated_slopeNormal q t]
    exact hframe
  change ArgCCW (slopeNormal r) (slopeNormal s) (slopeNormal t)
  exact (argCCW_mul_left hk hnr hns hnt).mp hprod

/-- A positive half-plane chart orders two normals around the antipode of its lower normal. -/
theorem slopeCCW_positive_nested_antipode {q : Plane} (hq : q ≠ 0)
    {rlo ra rb : Plane →L[ℝ] ℝ}
    (hlo : 0 < rlo q) (ha : 0 < ra q) (hb : 0 < rb q)
    (hloA : supportFrameSlope q rlo ≤ supportFrameSlope q ra)
    (hAB : supportFrameSlope q ra < supportFrameSlope q rb) :
    SlopeCCW rb (-rlo) ra := by
  have hframeArg := argCCW_positive_re_antipode
    (z₀ := supportFrame q rlo) (z₁ := supportFrame q ra) (z₂ := supportFrame q rb)
    (by simpa [supportFrame] using hlo) (by simpa [supportFrame] using ha)
    (by simpa [supportFrame] using hb)
    (by simpa [supportFrame, supportFrameSlope] using hloA)
    (by simpa [supportFrame, supportFrameSlope] using hAB)
  have hnegFrame : supportFrame q (-rlo) = -supportFrame q rlo := by
    apply Complex.ext <;> simp [supportFrame]
  have hframe : ArgCCW (supportFrame q rb) (supportFrame q (-rlo)) (supportFrame q ra) := by
    rw [hnegFrame]
    exact hframeArg
  have hqC : InnerCone.complexOfPlane q ≠ 0 := by
    intro hz
    apply hq
    exact InnerCone.complexOfPlane.injective (by simpa using hz)
  have hk : star (InnerCone.complexOfPlane q) ≠ 0 := by simpa using hqC
  have hnormal_ne {r : Plane →L[ℝ] ℝ} (hr : r q ≠ 0) : slopeNormal r ≠ 0 := by
    intro hz
    have heq := supportFrame_eq_rotated_slopeNormal q r
    rw [hz] at heq
    have hre := congrArg Complex.re heq
    have hzero : r q = 0 := by simpa [supportFrame] using hre
    exact hr hzero
  have hnrB := hnormal_ne (ne_of_gt hb)
  have hnrA := hnormal_ne (ne_of_gt ha)
  have hnrNeg : slopeNormal (-rlo) ≠ 0 := by
    have hneg : slopeNormal (-rlo) = -slopeNormal rlo := by
      apply Complex.ext <;> simp [slopeNormal]
    rw [hneg]
    exact neg_ne_zero.mpr (hnormal_ne (ne_of_gt hlo))
  have hprod : ArgCCW
      (star (InnerCone.complexOfPlane q) * slopeNormal rb)
      (star (InnerCone.complexOfPlane q) * slopeNormal (-rlo))
      (star (InnerCone.complexOfPlane q) * slopeNormal ra) := by
    rw [← supportFrame_eq_rotated_slopeNormal q rb,
      ← supportFrame_eq_rotated_slopeNormal q (-rlo),
      ← supportFrame_eq_rotated_slopeNormal q ra]
    exact hframe
  change ArgCCW (slopeNormal rb) (slopeNormal (-rlo)) (slopeNormal ra)
  exact (argCCW_mul_left hk hnrB hnrNeg hnrA).mp hprod

/-- Strict ratio order in a positive half-plane chart gives a positive determinant of the
corresponding normal vectors. -/
theorem normal_det_pos_of_positive_frame_ratio {q : Plane} (hq : q ≠ 0)
    {r s : Plane →L[ℝ] ℝ} (hr : 0 < r q) (hs : 0 < s q)
    (horder : supportFrameSlope q r < supportFrameSlope q s) :
    0 < r (toPlane (1, 0)) * s (toPlane (0, 1)) -
      r (toPlane (0, 1)) * s (toPlane (1, 0)) := by
  have hqcoord : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hq
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have hqSq : 0 < q 0 ^ 2 + q 1 ^ 2 := by
    rcases hqcoord with h0 | h1
    · have hpos : 0 < q 0 ^ 2 := sq_pos_of_ne_zero h0
      exact add_pos_of_pos_of_nonneg hpos (sq_nonneg _)
    · have hpos : 0 < q 1 ^ 2 := sq_pos_of_ne_zero h1
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) hpos
  have hratio : r (planeRot q) / r q < s (planeRot q) / s q := by
    simpa [supportFrameSlope] using horder
  have hframe : 0 < r q * s (planeRot q) - s q * r (planeRot q) := by
    rw [div_lt_div_iff₀ hr hs] at hratio
    linarith only [hratio]
  have hid := supportFrame_det_eq q r s
  rw [← mul_pos_iff_of_pos_left hqSq]
  rw [← hid]
  exact hframe

/-- On the support set at a nonzero boundary point, the transverse coordinate determines the
supporting functional. -/
theorem cornerSupportParam_injective {μ : PlaneNorm} {p : Plane} (hp : μ.1 p = 1)
    {r s : Plane →L[ℝ] ℝ} (hr : r ∈ supportSet μ p) (hs : s ∈ supportSet μ p)
    (hcoord : cornerSupportParam p r = cornerSupportParam p s) : r = s := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h] at hp
    simp at hp
  have hcoords : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hp0
    ext i
    fin_cases i <;> simp [h.1, h.2]
  let m : ℝ := p 0 ^ 2 + p 1 ^ 2
  have hm : m ≠ 0 := by
    dsimp [m]
    rcases hcoords with h0 | h1
    · have : 0 < p 0 ^ 2 := sq_pos_of_ne_zero h0
      exact (add_pos_of_pos_of_nonneg this (sq_nonneg _)).ne'
    · have : 0 < p 1 ^ 2 := sq_pos_of_ne_zero h1
      exact (add_pos_of_nonneg_of_pos (sq_nonneg _) this).ne'
  let q : Plane := planeRot p
  have he₀ : toPlane (1, 0) = (p 0 / m) • p + (-p 1 / m) • q := by
    ext i
    fin_cases i
    · simp [q, planeRot, toPlane, m]
      field_simp [hm, m]
    · simp [q, planeRot, toPlane, m]
      field_simp [hm, m]
      all_goals ring
  have he₁ : toPlane (0, 1) = (p 1 / m) • p + (p 0 / m) • q := by
    ext i
    fin_cases i <;> simp [q, planeRot, toPlane, m] <;> field_simp [hm, m] <;> ring
  have hrp : r p = 1 := hr.2
  have hsp : s p = 1 := hs.2
  have hrq : r q = s q := hcoord
  have hr₀ : r (toPlane (1, 0)) = s (toPlane (1, 0)) := by
    rw [he₀]
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul, hrp, hsp, hrq]
  have hr₁ : r (toPlane (0, 1)) = s (toPlane (0, 1)) := by
    rw [he₁]
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul, hrp, hsp, hrq]
  apply ContinuousLinearMap.ext
  intro x
  have hx : x = x 0 • toPlane (1, 0) + x 1 • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  rw [hx, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hr₀, hr₁]

/-- The supporting functionals at a fixed boundary point form a convex set. -/
theorem corner_supportSet_convex (μ : PlaneNorm) {p : Plane} (hp : μ.1 p = 1) :
    Convex ℝ (supportSet μ p) := by
  intro r hr s hs a b ha hb hab
  obtain ⟨_, _, _, hrle⟩ := hr.1
  obtain ⟨_, _, _, hsle⟩ := hs.1
  have hvalue : (a • r + b • s) p = 1 := by
    change a * r p + b * s p = 1
    rw [hr.2, hs.2]
    simpa only [mul_one] using hab
  refine ⟨⟨p, hp, hvalue, ?_⟩, hvalue⟩
  intro z hz
  change a * r z + b * s z ≤ 1
  calc
    a * r z + b * s z ≤ a * 1 + b * 1 := add_le_add
      (mul_le_mul_of_nonneg_left (hrle z hz) ha)
      (mul_le_mul_of_nonneg_left (hsle z hz) hb)
    _ = 1 := by simpa only [mul_one] using hab

/-- A corner support set is compact. -/
theorem corner_supportSet_compact (μ : PlaneNorm) (p : Plane) :
    IsCompact (supportSet μ p) := by
  have hbase : IsCompact {r : Plane →L[ℝ] ℝ | IsSupporting μ r} :=
    AhlbergHoffman.Convex.isCompact_setOf_isSupporting μ.2
  have heval : Continuous (fun r : Plane →L[ℝ] ℝ => r p) :=
    continuous_id.clm_apply continuous_const
  have hclosed : IsClosed {r : Plane →L[ℝ] ℝ | r p = 1} :=
    isClosed_eq heval continuous_const
  have hEq : supportSet μ p =
      {r : Plane →L[ℝ] ℝ | IsSupporting μ r} ∩ {r : Plane →L[ℝ] ℝ | r p = 1} := by
    ext r
    simp [supportSet]
  rw [hEq]
  exact hbase.inter_right hclosed

/-- The scalar coordinates of a nontrivial corner support set fill the interval between their
minimum and maximum. -/
theorem exists_corner_support_param_endpoints {μ : PlaneNorm} {p : Plane}
    (hcorner : IsCorner μ p) :
    ∃ rMinus rPlus : Plane →L[ℝ] ℝ, rMinus ∈ supportSet μ p ∧ rPlus ∈ supportSet μ p ∧
      cornerSupportParam p rMinus < cornerSupportParam p rPlus ∧
      ∀ r ∈ supportSet μ p,
        cornerSupportParam p rMinus ≤ cornerSupportParam p r ∧
          cornerSupportParam p r ≤ cornerSupportParam p rPlus := by
  let S := supportSet μ p
  have hp : μ.1 p = 1 := hcorner.1
  have hne : S.Nonempty := by
    rcases hcorner.2 with ⟨r, hr, s, hs, -⟩
    exact ⟨r, hr⟩
  have hc : IsCompact S := corner_supportSet_compact μ p
  have hcont : Continuous (cornerSupportParam p) := by
    change Continuous (fun r : Plane →L[ℝ] ℝ => r (planeRot p))
    exact continuous_id.clm_apply continuous_const
  obtain ⟨rMinus, hrMinus, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
  obtain ⟨rPlus, hrPlus, hmax⟩ := hc.exists_isMaxOn hne hcont.continuousOn
  have hbounds : ∀ r ∈ S,
      cornerSupportParam p rMinus ≤ cornerSupportParam p r ∧
        cornerSupportParam p r ≤ cornerSupportParam p rPlus := by
    intro r hr
    exact ⟨hmin hr, hmax hr⟩
  have hlt : cornerSupportParam p rMinus < cornerSupportParam p rPlus := by
    rcases hcorner.2 with ⟨r, hr, s, hs, hrs⟩
    have hcoord : cornerSupportParam p r ≠ cornerSupportParam p s := by
      intro heq
      exact hrs (cornerSupportParam_injective hp hr hs heq)
    by_contra hnot
    have hba : cornerSupportParam p rPlus ≤ cornerSupportParam p rMinus := le_of_not_gt hnot
    have heqr : cornerSupportParam p r = cornerSupportParam p rMinus :=
      le_antisymm (le_trans (hmax hr) hba) (hmin hr)
    have heqs : cornerSupportParam p s = cornerSupportParam p rMinus :=
      le_antisymm (le_trans (hmax hs) hba) (hmin hs)
    exact hcoord (heqr.trans heqs.symm)
  exact ⟨rMinus, rPlus, hrMinus, hrPlus, hlt, hbounds⟩

/-- The minimum and maximum transverse coordinates of a corner support set are its two extreme
points. -/
theorem exists_corner_support_extreme_endpoints {μ : PlaneNorm} {p : Plane}
    (hcorner : IsCorner μ p) :
    ∃ rMinus rPlus : Plane →L[ℝ] ℝ,
      rMinus ∈ (supportSet μ p).extremePoints ℝ ∧
      rPlus ∈ (supportSet μ p).extremePoints ℝ ∧
      cornerSupportParam p rMinus < cornerSupportParam p rPlus ∧
      ∀ r ∈ supportSet μ p,
        cornerSupportParam p rMinus ≤ cornerSupportParam p r ∧
          cornerSupportParam p r ≤ cornerSupportParam p rPlus := by
  obtain ⟨rMinus, rPlus, hrMinus, hrPlus, hlt, hbounds⟩ :=
    exists_corner_support_param_endpoints hcorner
  have hp : μ.1 p = 1 := hcorner.1
  have hconv : Convex ℝ (supportSet μ p) := corner_supportSet_convex μ hp
  have hminExtreme : rMinus ∈ (supportSet μ p).extremePoints ℝ := by
    rw [hconv.mem_extremePoints_iff_convex_sdiff]
    refine ⟨hrMinus, ?_⟩
    intro s hs t ht a b ha hb hab
    have hsa : cornerSupportParam p rMinus < cornerSupportParam p s := by
      rcases hs with ⟨hs, hsr⟩
      have hle := (hbounds s hs).1
      have hne : cornerSupportParam p rMinus ≠ cornerSupportParam p s := by
        intro heq
        exact hsr (cornerSupportParam_injective hp hrMinus hs heq).symm
      exact lt_of_le_of_ne hle hne
    have hta : cornerSupportParam p rMinus < cornerSupportParam p t := by
      rcases ht with ⟨ht, htr⟩
      have hle := (hbounds t ht).1
      have hne : cornerSupportParam p rMinus ≠ cornerSupportParam p t := by
        intro heq
        exact htr (cornerSupportParam_injective hp hrMinus ht heq).symm
      exact lt_of_le_of_ne hle hne
    have hparam : cornerSupportParam p (a • s + b • t) =
        a * cornerSupportParam p s + b * cornerSupportParam p t := by
      simp [cornerSupportParam, smul_eq_mul]
    have hneq : a • s + b • t ≠ rMinus := by
      intro heq
      have hval := congrArg (cornerSupportParam p) heq
      rw [hparam] at hval
      have hcomb : cornerSupportParam p rMinus <
          a * cornerSupportParam p s + b * cornerSupportParam p t := by
        have h₁ : 0 ≤ a * (cornerSupportParam p s - cornerSupportParam p rMinus) :=
          mul_nonneg ha (le_of_lt (sub_pos.mpr hsa))
        have h₂ : 0 ≤ b * (cornerSupportParam p t - cornerSupportParam p rMinus) :=
          mul_nonneg hb (le_of_lt (sub_pos.mpr hta))
        have hpos : 0 < a ∨ 0 < b := by
          by_contra hn
          push Not at hn
          linarith
        have hsum : 0 < a * (cornerSupportParam p s - cornerSupportParam p rMinus) +
            b * (cornerSupportParam p t - cornerSupportParam p rMinus) := by
          rcases hpos with ha' | hb'
          · exact add_pos_of_pos_of_nonneg
              (mul_pos ha' (sub_pos.mpr hsa)) h₂
          · exact add_pos_of_nonneg_of_pos h₁ (mul_pos hb' (sub_pos.mpr hta))
        have hzero : a * (cornerSupportParam p s - cornerSupportParam p rMinus) +
            b * (cornerSupportParam p t - cornerSupportParam p rMinus) = 0 := by
          calc
            _ = (a * cornerSupportParam p s + b * cornerSupportParam p t) -
                (a + b) * cornerSupportParam p rMinus := by ring
            _ = cornerSupportParam p rMinus - (a + b) * cornerSupportParam p rMinus := by
              rw [hval]
            _ = 0 := by rw [hab]; ring
        linarith
      linarith
    exact ⟨hconv hs.1 ht.1 ha hb hab, hneq⟩
  have hmaxExtreme : rPlus ∈ (supportSet μ p).extremePoints ℝ := by
    rw [hconv.mem_extremePoints_iff_convex_sdiff]
    refine ⟨hrPlus, ?_⟩
    intro s hs t ht a b ha hb hab
    have hsa : cornerSupportParam p s < cornerSupportParam p rPlus := by
      rcases hs with ⟨hs, hsr⟩
      have hle := (hbounds s hs).2
      have hne : cornerSupportParam p s ≠ cornerSupportParam p rPlus := by
        intro heq
        exact hsr (cornerSupportParam_injective hp hs hrPlus heq)
      exact lt_of_le_of_ne hle hne
    have hta : cornerSupportParam p t < cornerSupportParam p rPlus := by
      rcases ht with ⟨ht, htr⟩
      have hle := (hbounds t ht).2
      have hne : cornerSupportParam p t ≠ cornerSupportParam p rPlus := by
        intro heq
        exact htr (cornerSupportParam_injective hp ht hrPlus heq)
      exact lt_of_le_of_ne hle hne
    have hparam : cornerSupportParam p (a • s + b • t) =
        a * cornerSupportParam p s + b * cornerSupportParam p t := by
      simp [cornerSupportParam, smul_eq_mul]
    have hneq : a • s + b • t ≠ rPlus := by
      intro heq
      have hval := congrArg (cornerSupportParam p) heq
      rw [hparam] at hval
      have hcomb : a * cornerSupportParam p s + b * cornerSupportParam p t <
          cornerSupportParam p rPlus := by
        have h₁ : 0 ≤ a * (cornerSupportParam p rPlus - cornerSupportParam p s) :=
          mul_nonneg ha (le_of_lt (sub_pos.mpr hsa))
        have h₂ : 0 ≤ b * (cornerSupportParam p rPlus - cornerSupportParam p t) :=
          mul_nonneg hb (le_of_lt (sub_pos.mpr hta))
        have hpos : 0 < a ∨ 0 < b := by
          by_contra hn
          push Not at hn
          linarith
        have hsum : 0 < a * (cornerSupportParam p rPlus - cornerSupportParam p s) +
            b * (cornerSupportParam p rPlus - cornerSupportParam p t) := by
          rcases hpos with ha' | hb'
          · exact add_pos_of_pos_of_nonneg
              (mul_pos ha' (sub_pos.mpr hsa)) h₂
          · exact add_pos_of_nonneg_of_pos h₁ (mul_pos hb' (sub_pos.mpr hta))
        have hzero : a * (cornerSupportParam p rPlus - cornerSupportParam p s) +
            b * (cornerSupportParam p rPlus - cornerSupportParam p t) = 0 := by
          calc
            _ = (a + b) * cornerSupportParam p rPlus -
                (a * cornerSupportParam p s + b * cornerSupportParam p t) := by ring
            _ = (a + b) * cornerSupportParam p rPlus - cornerSupportParam p rPlus := by
              rw [hval]
            _ = 0 := by rw [hab]; ring
        linarith
      linarith
    exact ⟨hconv hs.1 ht.1 ha hb hab, hneq⟩
  exact ⟨rMinus, rPlus, hminExtreme, hmaxExtreme, hlt, hbounds⟩

/-- Every support at a corner is a convex combination of the two transverse-coordinate endpoints. -/
theorem corner_supportSet_segment_representation {μ : PlaneNorm} {p : Plane}
    (hcorner : IsCorner μ p) :
    ∃ rMinus rPlus : Plane →L[ℝ] ℝ,
      rMinus ∈ (supportSet μ p).extremePoints ℝ ∧
      rPlus ∈ (supportSet μ p).extremePoints ℝ ∧
      cornerSupportParam p rMinus < cornerSupportParam p rPlus ∧
      (∀ r ∈ supportSet μ p,
        cornerSupportParam p rMinus ≤ cornerSupportParam p r ∧
          cornerSupportParam p r ≤ cornerSupportParam p rPlus) ∧
      (∀ r ∈ supportSet μ p, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
        r = a • rMinus + b • rPlus) := by
  obtain ⟨rMinus, rPlus, hminExtreme, hmaxExtreme, hlt, hbounds⟩ :=
    exists_corner_support_extreme_endpoints hcorner
  have hp : μ.1 p = 1 := hcorner.1
  have hconv : Convex ℝ (supportSet μ p) := corner_supportSet_convex μ hp
  refine ⟨rMinus, rPlus, hminExtreme, hmaxExtreme, hlt, hbounds, ?_⟩
  intro r hr
  have hbound := hbounds r hr
  let d := cornerSupportParam p rPlus - cornerSupportParam p rMinus
  have hd : 0 < d := by dsimp [d]; linarith
  let a := (cornerSupportParam p rPlus - cornerSupportParam p r) / d
  let b := (cornerSupportParam p r - cornerSupportParam p rMinus) / d
  have ha : 0 ≤ a := by
    dsimp [a, d]
    exact div_nonneg (sub_nonneg.mpr hbound.2) (le_of_lt hd)
  have hb : 0 ≤ b := by
    dsimp [b, d]
    exact div_nonneg (sub_nonneg.mpr hbound.1) (le_of_lt hd)
  have hden : cornerSupportParam p rPlus - cornerSupportParam p rMinus ≠ 0 :=
    ne_of_gt (sub_pos.mpr hlt)
  have hab : a + b = 1 := by
    dsimp [a, b, d]
    field_simp [hden]
    ring_nf
  let r' := a • rMinus + b • rPlus
  have hr' : r' ∈ supportSet μ p := by
    dsimp [r']
    exact hconv hminExtreme.1 hmaxExtreme.1 ha hb hab
  have hlin : cornerSupportParam p r' =
      a * cornerSupportParam p rMinus + b * cornerSupportParam p rPlus := by
    simp [r', cornerSupportParam, smul_eq_mul]
  have hparam : a * cornerSupportParam p rMinus + b * cornerSupportParam p rPlus =
      cornerSupportParam p r := by
    dsimp [a, b, d]
    field_simp [hden]
    ring_nf
  have heq : r' = r := cornerSupportParam_injective hp hr' hr (hlin.trans hparam)
  exact ⟨a, b, ha, hb, hab, heq.symm⟩

/-- The slope ratio of a support in a positive half-plane lies between the ratios of the two
endpoint supports. -/
theorem corner_supportFrameSlope_between {μ : PlaneNorm} {p q : Plane}
    (hcorner : IsCorner μ p) (hq : q ≠ 0)
    (hpos : ∀ r ∈ supportSet μ p, 0 < r q) :
    ∃ rMinus rPlus : Plane →L[ℝ] ℝ,
      rMinus ∈ (supportSet μ p).extremePoints ℝ ∧
      rPlus ∈ (supportSet μ p).extremePoints ℝ ∧
      cornerSupportParam p rMinus < cornerSupportParam p rPlus ∧
      (∀ r ∈ supportSet μ p,
        cornerSupportParam p rMinus ≤ cornerSupportParam p r ∧
          cornerSupportParam p r ≤ cornerSupportParam p rPlus) ∧
      supportFrameSlope q rMinus ≠ supportFrameSlope q rPlus ∧
      ∀ r ∈ supportSet μ p,
        min (supportFrameSlope q rMinus) (supportFrameSlope q rPlus) ≤
            supportFrameSlope q r ∧
          supportFrameSlope q r ≤
            max (supportFrameSlope q rMinus) (supportFrameSlope q rPlus) := by
  obtain ⟨rMinus, rPlus, hminExtreme, hmaxExtreme, hlt, hbounds, hrepr⟩ :=
    corner_supportSet_segment_representation hcorner
  have hdiff : supportFrameSlope q rMinus ≠ supportFrameSlope q rPlus := by
    intro heq
    have heqFun := support_ratio_injective hq hminExtreme.1.1 hmaxExtreme.1.1
      (hpos rMinus hminExtreme.1) (hpos rPlus hmaxExtreme.1) heq
    have hparam := congrArg (cornerSupportParam p) heqFun
    exact (ne_of_lt hlt) hparam
  refine ⟨rMinus, rPlus, hminExtreme, hmaxExtreme, hlt, hbounds, hdiff, ?_⟩
  intro r hr
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hrepr r hr
  have hrq : r q = a * rMinus q + b * rPlus q := by
    rw [heq]
    simp [smul_eq_mul]
  have hrrot : r (planeRot q) = a * rMinus (planeRot q) + b * rPlus (planeRot q) := by
    rw [heq]
    simp [smul_eq_mul]
  have hden : 0 < a * rMinus q + b * rPlus q := by
    rw [← hrq]
    exact hpos r hr
  have hbetween := weighted_ratio_bounds (a := a) (b := b)
    (x := rMinus q) (y := rPlus q)
    (u := rMinus (planeRot q)) (v := rPlus (planeRot q)) ha hb
    (hpos rMinus hminExtreme.1) (hpos rPlus hmaxExtreme.1) hden
  have hratio : supportFrameSlope q r =
      (a * rMinus (planeRot q) + b * rPlus (planeRot q)) /
        (a * rMinus q + b * rPlus q) := by
    simp [supportFrameSlope, hrq, hrrot]
  rw [hratio]
  exact hbetween

/-- If the two corner support sets contain no antipodal pair, their union lies in a common open
half-plane of normals. The endpoints of the smallest interval in that chart are endpoints of one
of the two corner support sets. -/
theorem exists_disjoint_corner_outer_bracket {μ : PlaneNorm} {p₁ p₂ : Plane}
    (hcorner₁ : IsCorner μ p₁) (hcorner₂ : IsCorner μ p₂)
    (hdisj : ∀ r ∈ supportSet μ p₁, -r ∉ supportSet μ p₂) :
    ∃ r1m r1p r2m r2p rlo rhi : Plane →L[ℝ] ℝ,
      r1m ∈ (supportSet μ p₁).extremePoints ℝ ∧
      r1p ∈ (supportSet μ p₁).extremePoints ℝ ∧
      r2m ∈ (supportSet μ p₂).extremePoints ℝ ∧
      r2p ∈ (supportSet μ p₂).extremePoints ℝ ∧
      cornerSupportParam p₁ r1m < cornerSupportParam p₁ r1p ∧
      (∀ r ∈ supportSet μ p₁,
        cornerSupportParam p₁ r1m ≤ cornerSupportParam p₁ r ∧
          cornerSupportParam p₁ r ≤ cornerSupportParam p₁ r1p) ∧
      cornerSupportParam p₂ r2m < cornerSupportParam p₂ r2p ∧
      (∀ r ∈ supportSet μ p₂,
        cornerSupportParam p₂ r2m ≤ cornerSupportParam p₂ r ∧
          cornerSupportParam p₂ r ≤ cornerSupportParam p₂ r2p) ∧
      (rlo ∈ (supportSet μ p₁).extremePoints ℝ ∨
        rlo ∈ (supportSet μ p₂).extremePoints ℝ) ∧
      (rhi ∈ (supportSet μ p₁).extremePoints ℝ ∨
        rhi ∈ (supportSet μ p₂).extremePoints ℝ) ∧
      (∀ r ∈ supportSet μ p₁,
        supportFrameSlope (p₁ + p₂) rlo ≤ supportFrameSlope (p₁ + p₂) r ∧
          supportFrameSlope (p₁ + p₂) r ≤ supportFrameSlope (p₁ + p₂) rhi) ∧
      (∀ r ∈ supportSet μ p₂,
        supportFrameSlope (p₁ + p₂) rlo ≤ supportFrameSlope (p₁ + p₂) r ∧
          supportFrameSlope (p₁ + p₂) r ≤ supportFrameSlope (p₁ + p₂) rhi) ∧
      supportFrameSlope (p₁ + p₂) rlo < supportFrameSlope (p₁ + p₂) rhi := by
  classical
  have hp₁ : μ.1 p₁ = 1 := hcorner₁.1
  have hp₂ : μ.1 p₂ = 1 := hcorner₂.1
  have hpos := corner_support_pairing_pos hp₁ hp₂ hdisj
  obtain ⟨r₀, hr₀, -, -, -⟩ := hcorner₁.2
  have hq : p₁ + p₂ ≠ 0 := by
    intro heq
    have hz := hpos.1 r₀ hr₀
    rw [heq] at hz
    simp at hz
  obtain ⟨r1m, r1p, hr1m, hr1p, hparam₁, hbound₁, hne₁, hratio₁⟩ :=
    corner_supportFrameSlope_between hcorner₁ hq hpos.1
  obtain ⟨r2m, r2p, hr2m, hr2p, hparam₂, hbound₂, hne₂, hratio₂⟩ :=
    corner_supportFrameSlope_between hcorner₂ hq hpos.2
  let E : Finset (Plane →L[ℝ] ℝ) := {r1m, r1p, r2m, r2p}
  have hEne : E.Nonempty := by
    refine ⟨r1m, ?_⟩
    simp [E]
  let f : (Plane →L[ℝ] ℝ) → ℝ := supportFrameSlope (p₁ + p₂)
  obtain ⟨rlo, hrloE, hmin⟩ := Finset.exists_min_image E f hEne
  obtain ⟨rhi, hrhiE, hmax⟩ := Finset.exists_max_image E f hEne
  have hmemEndpoint : ∀ r ∈ E,
      r ∈ (supportSet μ p₁).extremePoints ℝ ∨ r ∈ (supportSet μ p₂).extremePoints ℝ := by
    intro r hr
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Or.inl hr1m
    · exact Or.inl hr1p
    · exact Or.inr hr2m
    · exact Or.inr hr2p
  have hrloType := hmemEndpoint rlo hrloE
  have hrhiType := hmemEndpoint rhi hrhiE
  have hmin₁ : f rlo ≤ min (f r1m) (f r1p) :=
    le_min (hmin r1m (by simp [E])) (hmin r1p (by simp [E]))
  have hmax₁ : max (f r1m) (f r1p) ≤ f rhi :=
    max_le (hmax r1m (by simp [E])) (hmax r1p (by simp [E]))
  have hmin₂ : f rlo ≤ min (f r2m) (f r2p) :=
    le_min (hmin r2m (by simp [E])) (hmin r2p (by simp [E]))
  have hmax₂ : max (f r2m) (f r2p) ≤ f rhi :=
    max_le (hmax r2m (by simp [E])) (hmax r2p (by simp [E]))
  have hrange₁ : ∀ r ∈ supportSet μ p₁, f rlo ≤ f r ∧ f r ≤ f rhi := by
    intro r hr
    obtain ⟨hlo, hhi⟩ := hratio₁ r hr
    exact ⟨hmin₁.trans hlo, hhi.trans hmax₁⟩
  have hrange₂ : ∀ r ∈ supportSet μ p₂, f rlo ≤ f r ∧ f r ≤ f rhi := by
    intro r hr
    obtain ⟨hlo, hhi⟩ := hratio₂ r hr
    exact ⟨hmin₂.trans hlo, hhi.trans hmax₂⟩
  have hlt : f rlo < f rhi := by
    have hle : f rlo ≤ f rhi := hmin rhi hrhiE
    by_contra hnot
    have heq : f rlo = f rhi := le_antisymm hle (le_of_not_gt hnot)
    have h0lo : f rlo ≤ f r1m := hmin r1m (by simp [E])
    have h0hi : f r1m ≤ f rhi := hmax r1m (by simp [E])
    have h1lo : f rlo ≤ f r1p := hmin r1p (by simp [E])
    have h1hi : f r1p ≤ f rhi := hmax r1p (by simp [E])
    have h0hi' := h0hi
    rw [← heq] at h0hi'
    have h1hi' := h1hi
    rw [← heq] at h1hi'
    have heq₀ : f r1m = f rlo := le_antisymm h0hi' h0lo
    have heq₁ : f rlo = f r1p := le_antisymm h1lo h1hi'
    exact hne₁ (heq₀.trans heq₁)
  refine ⟨r1m, r1p, r2m, r2p, rlo, rhi, hr1m, hr1p, hr2m, hr2p,
    hparam₁, hbound₁, hparam₂, hbound₂, hrloType, hrhiType, hrange₁, hrange₂, hlt⟩

/-- A point in the relative interior of a corner support set has transverse coordinate strictly
between the coordinates of its two extreme points. -/
theorem corner_supportInterior_param_between {μ : PlaneNorm} {p : Plane}
    {rMinus rPlus r : Plane →L[ℝ] ℝ}
    (hp : μ.1 p = 1) (hrMinus : rMinus ∈ supportSet μ p)
    (hrPlus : rPlus ∈ supportSet μ p)
    (hmin : ∀ s ∈ supportSet μ p, cornerSupportParam p rMinus ≤ cornerSupportParam p s)
    (hmax : ∀ s ∈ supportSet μ p, cornerSupportParam p s ≤ cornerSupportParam p rPlus)
    (hminExtreme : rMinus ∈ (supportSet μ p).extremePoints ℝ)
    (hmaxExtreme : rPlus ∈ (supportSet μ p).extremePoints ℝ)
    (hr : r ∈ supportInterior μ p) :
    cornerSupportParam p rMinus < cornerSupportParam p r ∧
      cornerSupportParam p r < cornerSupportParam p rPlus := by
  have hrs : r ∈ supportSet μ p := hr.1
  have hrnot : r ∉ (supportSet μ p).extremePoints ℝ := hr.2
  have hlo : cornerSupportParam p rMinus ≤ cornerSupportParam p r := hmin r hrs
  have hhi : cornerSupportParam p r ≤ cornerSupportParam p rPlus := hmax r hrs
  constructor
  · by_contra h
    have heq : cornerSupportParam p rMinus = cornerSupportParam p r := le_antisymm hlo (le_of_not_gt h)
    have hrEq : rMinus = r := cornerSupportParam_injective hp hrMinus hrs heq
    exact hrnot (hrEq ▸ hminExtreme)
  · by_contra h
    have heq : cornerSupportParam p r = cornerSupportParam p rPlus := le_antisymm hhi (le_of_not_gt h)
    have hrEq : r = rPlus := cornerSupportParam_injective hp hrs hrPlus heq
    exact hrnot (hrEq ▸ hmaxExtreme)

/-- The two endpoints of a corner support set are ordered counterclockwise around every interior
supporting normal. -/
theorem slopeCCW_corner_supportInterior {μ : PlaneNorm} {p : Plane}
    {rMinus rPlus : Plane →L[ℝ] ℝ}
    (hp : μ.1 p = 1) (hrMinus : rMinus ∈ supportSet μ p)
    (hrPlus : rPlus ∈ supportSet μ p)
    (hmin : ∀ s ∈ supportSet μ p, cornerSupportParam p rMinus ≤ cornerSupportParam p s)
    (hmax : ∀ s ∈ supportSet μ p, cornerSupportParam p s ≤ cornerSupportParam p rPlus)
    (hminExtreme : rMinus ∈ (supportSet μ p).extremePoints ℝ)
    (hmaxExtreme : rPlus ∈ (supportSet μ p).extremePoints ℝ)
    {r : Plane →L[ℝ] ℝ} (hr : r ∈ supportInterior μ p) : SlopeCCW rMinus r rPlus := by
  have hparam := corner_supportInterior_param_between hp hrMinus hrPlus hmin hmax
    hminExtreme hmaxExtreme hr
  have hp0 : p ≠ 0 := by
    intro h
    rw [h] at hp
    simp at hp
  apply slopeCCW_of_positive_frame_ratios hp0
  · rw [hrMinus.2]
    positivity
  · rw [hr.1.2]
    positivity
  · rw [hrPlus.2]
    positivity
  · simpa [cornerSupportParam, hrMinus.2, hr.1.2] using hparam.1
  · simpa [cornerSupportParam, hr.1.2, hrPlus.2] using hparam.2

end AhlbergHoffman.A2.PartC
