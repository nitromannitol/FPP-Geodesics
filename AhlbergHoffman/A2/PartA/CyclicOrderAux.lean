/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CompareAux
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Infra.Convex.Basic

/-!
# Slopes, coalescence, and degenerate circular orders

Asymptotic linear functionals are unique without any regularity assumption on
the shape. Distinct supporting functionals have distinct arguments. These facts
separate the degenerate cases of the cyclic-order statement of the comparison lemma.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418

theorem linear_eq_of_asympLinearTo {f : ℤ × ℤ → ℝ} {r s : Plane →L[ℝ] ℝ}
    (hr : AsympLinearTo f r) (hs : AsympLinearTo f s) : r = s := by
  have heq : ∀ v : ℤ × ℤ, r (toPlane v) = s (toPlane v) := by
    intro v
    by_contra hne
    let d := |r (toPlane v) - s (toPlane v)|
    have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
    let c := ‖toPlane v‖ + 1
    have hc : 0 < c := by positivity
    obtain ⟨Kr, hKr, hbr⟩ := exists_bound_of_tendsto hr (show 0 < d / (4 * c) by positivity)
    obtain ⟨Ks, hKs, hbs⟩ := exists_bound_of_tendsto hs (show 0 < d / (4 * c) by positivity)
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * (Kr + Ks) / d)
    have hn' : 2 * (Kr + Ks) < (n : ℝ) * d := (div_lt_iff₀ hd).mp hn
    have hnorm : ‖toPlane (n • v)‖ = n * ‖toPlane v‖ := by
      rw [← natCast_zsmul, toPlane_zsmul, norm_smul]
      simp
    have hmap (t : Plane →L[ℝ] ℝ) : t (toPlane (n • v)) = n * t (toPlane v) := by
      rw [← natCast_zsmul, toPlane_zsmul, map_smul, smul_eq_mul, Int.cast_natCast]
    have hdiff : (n : ℝ) * d ≤ |f (n • v) - r (toPlane (n • v))| +
        |f (n • v) - s (toPlane (n • v))| := by
      calc
        (n : ℝ) * d = |r (toPlane (n • v)) - s (toPlane (n • v))| := by
          rw [hmap r, hmap s, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        _ ≤ |f (n • v) - r (toPlane (n • v))| + |f (n • v) - s (toPlane (n • v))| := by
          calc
            |r (toPlane (n • v)) - s (toPlane (n • v))| =
                |(f (n • v) - r (toPlane (n • v))) -
                  (f (n • v) - s (toPlane (n • v)))| := by
                    rw [sub_sub_sub_cancel_left, abs_sub_comm]
            _ ≤ _ := abs_sub _ _
    have hsmall : d / (4 * c) * ((n : ℝ) * ‖toPlane v‖) ≤ d / 4 * n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * c)]
      have hnv := norm_nonneg (toPlane v)
      have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      dsimp only [c]
      nlinarith
    have h₁ := hbr (n • v)
    have h₂ := hbs (n • v)
    rw [hnorm] at h₁ h₂
    linarith
  have h0 : r Convex.e0 = s Convex.e0 := by
    have he : toPlane (1, 0) = Convex.e0 := by ext i; fin_cases i <;> simp [toPlane]
    simpa only [he] using heq (1, 0)
  have h1 : r Convex.e1 = s Convex.e1 := by
    have he : toPlane (0, 1) = Convex.e1 := by ext i; fin_cases i <;> simp [toPlane]
    simpa only [he] using heq (0, 1)
  ext u
  conv_lhs => rw [Convex.decomp u]
  conv_rhs => rw [Convex.decomp u]
  simp only [map_add, map_smul, h0, h1]

theorem slope_eq_of_busemannLinearTo_coalesce {ω : Config} {g h : ℕ → ℤ × ℤ}
    {r s : Plane →L[ℝ] ℝ} (hg : BusemannLinearTo ω g r) (hh : BusemannLinearTo ω h s)
    (hc : Coalesce g h) : r = s := by
  obtain ⟨B, hB, hBr⟩ := hg
  obtain ⟨C, hC, hCs⟩ := hh
  have heq : B = C := isBusemann_unique (IsBusemann.of_coalesce hB hc) hC
  rw [heq] at hBr
  exact linear_eq_of_asympLinearTo hBr hCs

theorem ae_busemannLinearTo_all_roots {P : Measure Config}
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) : ∀ᵐ ω ∂P, ∀ x, BusemannLinearTo ω (G ω x) r := by
  filter_upwards [hG.2, hG.1.2.2.2] with ω hlin hcoal x
  obtain ⟨B, hB, hBr⟩ := hlin
  exact ⟨B, IsBusemann.of_coalesce hB (hcoal 0 x), hBr⟩

theorem ae_not_coalesce_of_slopes_ne {P : Measure Config}
    {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r s : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) (hH : IsCanonicalFamily P H s) (hne : r ≠ s) :
    ∀ᵐ ω ∂P, ∀ x y, ¬ Coalesce (G ω x) (H ω y) := by
  filter_upwards [ae_busemannLinearTo_all_roots hG, ae_busemannLinearTo_all_roots hH]
    with ω hg hh x y hc
  exact hne (slope_eq_of_busemannLinearTo_coalesce (hg x) (hh y) hc)

theorem slopeCCW_rotate {r s t : Plane →L[ℝ] ℝ} (h : SlopeCCW r s t) :
    SlopeCCW s t r := h.rotate

theorem slopeCCW_not_swap {r s t : Plane →L[ℝ] ℝ} (h : SlopeCCW r s t) :
    ¬ SlopeCCW r t s := h.not_swap

theorem slopeCCW_pairwise_ne {r s t : Plane →L[ℝ] ℝ} (h : SlopeCCW r s t) :
    r ≠ s ∧ s ≠ t ∧ r ≠ t := by
  have first_ne : ∀ {r s t : Plane →L[ℝ] ℝ}, SlopeCCW r s t → r ≠ s := by
    intro r s t h he
    subst s
    exact h.not_swap h.rotate
  exact ⟨first_ne h, first_ne h.rotate, (first_ne h.rotate.rotate).symm⟩

theorem endsCCW_pairwise_ne {g h k : ℕ → ℤ × ℤ} (ho : EndsCCW g h k) :
    g ≠ h ∧ h ≠ k ∧ g ≠ k := by
  have first_ne : ∀ {g h k : ℕ → ℤ × ℤ}, EndsCCW g h k → g ≠ h := by
    intro g h k ho he
    subst h
    exact ho.not_swap ho.rotate
  exact ⟨first_ne ho, first_ne ho.rotate, (first_ne ho.rotate.rotate).symm⟩

theorem supporting_eq_of_pos_smul {μ : PlaneNorm} {r s : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s) {c : ℝ} (hc : 0 < c)
    (he : s = c • r) : s = r := by
  obtain ⟨p, hpμ, hpr, hple⟩ := hr
  obtain ⟨q, hqμ, hqs, hqle⟩ := hs
  have hc1 : c ≤ 1 := by
    have := hqle p hpμ.le
    simpa only [he, smul_apply, smul_eq_mul, hpr, mul_one] using this
  have hc2 : 1 ≤ c := by
    have hq : r q ≤ 1 := hple q hqμ.le
    have hcq : c * r q = 1 := by
      simpa only [he, smul_apply, smul_eq_mul] using hqs
    have := mul_le_mul_of_nonneg_left hq hc.le
    linarith
  have : c = 1 := le_antisymm hc1 hc2
  simpa only [this, one_smul] using he

/-- The Euclidean normal of a real linear functional on the plane. -/
noncomputable def slopeNormal (r : Plane →L[ℝ] ℝ) : ℂ :=
  ⟨r (toPlane (1, 0)), r (toPlane (0, 1))⟩

theorem slopeNormal_injective : Function.Injective slopeNormal := by
  intro r s he
  have h0 : r Convex.e0 = s Convex.e0 := by
    have hp : toPlane (1, 0) = Convex.e0 := by ext i; fin_cases i <;> simp [toPlane]
    simpa only [slopeNormal, hp] using congrArg Complex.re he
  have h1 : r Convex.e1 = s Convex.e1 := by
    have hp : toPlane (0, 1) = Convex.e1 := by ext i; fin_cases i <;> simp [toPlane]
    simpa only [slopeNormal, hp] using congrArg Complex.im he
  ext u
  conv_lhs => rw [Convex.decomp u]
  conv_rhs => rw [Convex.decomp u]
  simp only [map_add, map_smul, h0, h1]

theorem slopeNormal_smul (c : ℝ) (r : Plane →L[ℝ] ℝ) :
    slopeNormal (c • r) = (c : ℂ) * slopeNormal r := by
  apply Complex.ext <;> simp [slopeNormal, Complex.mul_re, Complex.mul_im]

theorem slopeNormal_ne_zero_of_supporting {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) : slopeNormal r ≠ 0 := by
  intro he
  have hzero : r = 0 := slopeNormal_injective (he.trans (by
    apply Complex.ext <;> simp [slopeNormal]))
  obtain ⟨p, -, hp, -⟩ := hr
  rw [hzero] at hp
  norm_num at hp

theorem supporting_eq_of_slopeNormal_arg_eq {μ : PlaneNorm} {r s : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s)
    (he : (slopeNormal r).arg = (slopeNormal s).arg) : r = s := by
  have hnr := slopeNormal_ne_zero_of_supporting hr
  have hns := slopeNormal_ne_zero_of_supporting hs
  let c := ‖slopeNormal s‖ / ‖slopeNormal r‖
  have hc : 0 < c := div_pos (norm_pos_iff.mpr hns) (norm_pos_iff.mpr hnr)
  have heq : s = c • r := by
    apply slopeNormal_injective
    rw [slopeNormal_smul]
    simpa only [c, Complex.ofReal_div] using ((Complex.arg_eq_arg_iff hnr hns).mp he).symm
  exact (supporting_eq_of_pos_smul hr hs hc heq).symm

theorem argCCW_or_argCCW_of_arg_ne {a b c : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a.arg ≠ b.arg) (hbc : b.arg ≠ c.arg) (hac : a.arg ≠ c.arg) :
    ArgCCW a b c ∨ ArgCCW a c b := by
  rcases lt_or_gt_of_ne hab with hab | hab <;>
    rcases lt_or_gt_of_ne hbc with hbc | hbc <;>
    rcases lt_or_gt_of_ne hac with hac | hac
  all_goals first
    | exact Or.inl ⟨ha, hb, hc, Or.inl ⟨hab, hbc⟩⟩
    | exact Or.inl ⟨ha, hb, hc, Or.inr (Or.inl ⟨hbc, hac⟩)⟩
    | exact Or.inl ⟨ha, hb, hc, Or.inr (Or.inr ⟨hac, hab⟩)⟩
    | exact Or.inr ⟨ha, hc, hb, Or.inl ⟨hac, hbc⟩⟩
    | exact Or.inr ⟨ha, hc, hb, Or.inr (Or.inl ⟨hbc, hab⟩)⟩
    | exact Or.inr ⟨ha, hc, hb, Or.inr (Or.inr ⟨hab, hac⟩)⟩

theorem slopeCCW_or_slopeCCW_of_supporting {μ : PlaneNorm} {r s t : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s) (ht : IsSupporting μ t)
    (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t) :
    SlopeCCW r s t ∨ SlopeCCW r t s := by
  exact argCCW_or_argCCW_of_arg_ne (slopeNormal_ne_zero_of_supporting hr)
    (slopeNormal_ne_zero_of_supporting hs) (slopeNormal_ne_zero_of_supporting ht)
    (fun he => hrs (supporting_eq_of_slopeNormal_arg_eq hr hs he))
    (fun he => hst (supporting_eq_of_slopeNormal_arg_eq hs ht he))
    (fun he => hrt (supporting_eq_of_slopeNormal_arg_eq hr ht he))

end AhlbergHoffman.A2.PartA
