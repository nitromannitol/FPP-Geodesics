/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.Obligations.TheoremA
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.Infra.Shape.Norm
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2CornerGeometry
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2CommonValue

/-!
# Affine slopes in a gap, and affine scaling of linear Busemann functions

A supporting functional `r` strictly inside a gap `(a, b)` of the slope set is an
interior point of the segment `[a, b]`, and a linear Busemann function that is `o(‖z‖)`-close to `r`
is uniformly `o(L)`-close on the box `K_{3L}`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman.A2 AhlbergHoffman.A2.PartA

theorem gapAff_cyc_closed_left {α ρ β ε1 ε2 : ℝ} (h1 : cyclicAngle α ρ β)
    (h3 : cyclicAngle ε1 ρ ε2) (h4 : ¬ cyclicAngle α ε1 β) :
    cyclicAngle ε1 α ε2 ∨ α = ε1 ∨ α = ε2 := by
  unfold cyclicAngle at *
  push Not at h4
  obtain ⟨i1, i2, i3⟩ := h4
  have hab : α < β ∨ β < α := by
    rcases h1 with h | h | h
    · exact Or.inl (h.1.trans h.2)
    · exact Or.inr h.2
    · exact Or.inr h.1
  rcases hab with hab | hab
  · have hρ : α < ρ ∧ ρ < β := by
      rcases h1 with h | h | h
      · exact h
      · exfalso; linarith [h.1, h.2]
      · exfalso; linarith [h.1, h.2]
    obtain ⟨hρ1, hρ2⟩ := hρ
    have a1 : ε1 < α ∨ ε1 = α ∨ β ≤ ε1 := by
      rcases lt_trichotomy ε1 α with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (i1 h))
    rcases a1 with a1 | a1 | a1 <;> rcases h3 with h3 | h3 | h3 <;>
    first
    | (exfalso; linarith)
    | (right; left; linarith)
    | (left; left; constructor <;> linarith)
    | (left; right; left; constructor <;> linarith)
    | (left; right; right; constructor <;> linarith)
  · have b1 : ε1 ≤ α := i3 hab
    have b2 : β ≤ ε1 := by
      by_contra h
      push Not at h
      exact absurd (i2 h) (not_le.mpr hab)
    have hρ : ρ < β ∨ α < ρ := by
      rcases h1 with h | h | h
      · exfalso; linarith [h.1, h.2]
      · exact Or.inl h.1
      · exact Or.inr h.2
    rcases hρ with hρ | hρ <;> rcases h3 with h3 | h3 | h3 <;> rcases b1.lt_or_eq with e | e <;>
    first
    | (exfalso; linarith)
    | (right; left; linarith)
    | (left; left; constructor <;> linarith)
    | (left; right; right; constructor <;> linarith)

theorem gapAff_cyc_neg {x y z : ℝ} (h : cyclicAngle x y z) : cyclicAngle (-z) (-y) (-x) := by
  unfold cyclicAngle at *
  rcases h with h | h | h
  · left; constructor <;> linarith
  · right; right; constructor <;> linarith
  · right; left; constructor <;> linarith

theorem gapAff_cyc_closed_right {α ρ β ε1 ε2 : ℝ} (h1 : cyclicAngle α ρ β)
    (h3 : cyclicAngle ε1 ρ ε2) (h5 : ¬ cyclicAngle α ε2 β) :
    cyclicAngle ε1 β ε2 ∨ β = ε1 ∨ β = ε2 := by
  have key := gapAff_cyc_closed_left (α := -β) (ρ := -ρ) (β := -α) (ε1 := -ε2) (ε2 := -ε1)
    (gapAff_cyc_neg h1) (gapAff_cyc_neg h3)
    (fun h => h5 (by simpa using gapAff_cyc_neg h))
  rcases key with h | h | h
  · left; simpa using gapAff_cyc_neg h
  · right; right; linarith
  · right; left; linarith

/-- Positive combination of two segment points: a supporting functional counterclockwise between two
points of `I_p` lies in `I_p`. -/
theorem gapAff_mem_supportSet_of_ccw {μ : PlaneNorm} {p : Plane} (hp : μ.1 p = 1)
    {e₁ e₂ s : Plane →L[ℝ] ℝ} (he₁ : e₁ ∈ supportSet μ p) (he₂ : e₂ ∈ supportSet μ p)
    (hlt : gapLam p e₁ < gapLam p e₂) (hs : IsSupporting μ s) (hccw : SlopeCCW e₁ s e₂) :
    s ∈ supportSet μ p := by
  have hnorm := normSq_pos_of_norm_eq_one hp
  have hdet : ∀ {x y : Plane →L[ℝ] ℝ}, x p = 1 → y p = 1 → gapLam p x < gapLam p y →
      0 < complexDet (slopeNormal x) (slopeNormal y) := by
    intro x y hx hy hlt
    have := gapLam_det hx hy
    have h2 : 0 < complexDet (slopeNormal x) (slopeNormal y) * (p 0 ^ 2 + p 1 ^ 2) := by
      rw [this]; linarith
    exact (mul_pos_iff_of_pos_right hnorm).mp h2
  have d₁₂ := hdet he₁.2 he₂.2 hlt
  have hd : 0 < complexDet (slopeNormal e₁) (slopeNormal s) ∧
      0 < complexDet (slopeNormal s) (slopeNormal e₂) := by
    rcases argCCW_two_pos_dets_of_ne_zero hccw with h | h | h
    · exact ⟨h.1, h.2⟩
    · have := complexDet_swap (slopeNormal e₁) (slopeNormal e₂)
      have h2 : 0 < complexDet (slopeNormal e₂) (slopeNormal e₁) := h.2
      exact absurd h2 (not_lt.mpr (by linarith))
    · have := complexDet_swap (slopeNormal e₁) (slopeNormal e₂)
      have h2 : 0 < complexDet (slopeNormal e₂) (slopeNormal e₁) := h.1
      exact absurd h2 (not_lt.mpr (by linarith))
  set D0 := complexDet (slopeNormal e₁) (slopeNormal e₂) with hD0
  set α := complexDet (slopeNormal s) (slopeNormal e₂) / D0 with hα
  set β := complexDet (slopeNormal e₁) (slopeNormal s) / D0 with hβ
  have hαpos : 0 < α := div_pos hd.2 d₁₂
  have hβpos : 0 < β := div_pos hd.1 d₁₂
  have hD' : D0 ≠ 0 := d₁₂.ne'
  have key_re : (slopeNormal s).re = α * (slopeNormal e₁).re + β * (slopeNormal e₂).re := by
    have h1 : (slopeNormal s).re * D0 = complexDet (slopeNormal s) (slopeNormal e₂) *
        (slopeNormal e₁).re + complexDet (slopeNormal e₁) (slopeNormal s) *
        (slopeNormal e₂).re := by
      rw [hD0]; unfold complexDet; ring
    rw [hα, hβ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD']
    linarith
  have key_im : (slopeNormal s).im = α * (slopeNormal e₁).im + β * (slopeNormal e₂).im := by
    have h1 : (slopeNormal s).im * D0 = complexDet (slopeNormal s) (slopeNormal e₂) *
        (slopeNormal e₁).im + complexDet (slopeNormal e₁) (slopeNormal s) *
        (slopeNormal e₂).im := by
      rw [hD0]; unfold complexDet; ring
    rw [hα, hβ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD']
    linarith
  have hcomb : s = α • e₁ + β • e₂ := by
    apply slopeNormal_injective
    rw [slopeNormal_add_smul]
    apply Complex.ext
    · simpa using key_re
    · simpa using key_im
  have hc : 0 < α + β := add_pos hαpos hβpos
  have hmem : (α / (α + β)) • e₁ + (β / (α + β)) • e₂ ∈ supportSet μ p :=
    supportSet_combo hp he₁ he₂ (div_pos hαpos hc).le (div_pos hβpos hc).le (by field_simp)
  have hrs : s = (α + β) • ((α / (α + β)) • e₁ + (β / (α + β)) • e₂) := by
    rw [hcomb, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc.ne',
      mul_div_cancel₀ _ hc.ne']
  have := supporting_eq_of_pos_smul hmem.1 hs hc hrs
  rw [this]
  exact hmem

theorem exists_mem_Ioo_eq_lineMap_of_isGap_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {a b r : Plane →L[ℝ] ℝ}
    (hab : IsGap (slopeSet P) a b) (hr : IsSupporting μ r) (harb : SlopeCCW a r b) :
    ∃ t ∈ Ioo (0 : ℝ) 1, r = a + t • (b - a) := by
  obtain ⟨p, hp, -, harc⟩ := exists_corner_of_isGap P hP μ hμ hab
  have hrI := harc r hr harb
  have hrS : r ∈ supportSet μ p := hrI.1
  have hrne : r ∉ (supportSet μ p).extremePoints ℝ := hrI.2
  obtain ⟨ha, hb, hne, hgap⟩ := hab
  have hext := extremePoints_supportSet_subset_slopeSet P hP μ hμ p hp
  have hcont := (continuous_gapLam p).continuousOn (s := supportSet μ p)
  obtain ⟨e₁, he₁, hmin⟩ := (isCompact_supportSet μ p).exists_isMinOn ⟨r, hrS⟩ hcont
  obtain ⟨e₂, he₂, hmax⟩ := (isCompact_supportSet μ p).exists_isMaxOn ⟨r, hrS⟩ hcont
  have hmin' : ∀ s ∈ supportSet μ p, gapLam p e₁ ≤ gapLam p s := fun s hs => hmin hs
  have hmax' : ∀ s ∈ supportSet μ p, gapLam p s ≤ gapLam p e₂ := fun s hs => hmax hs
  have hE₁ := extreme_of_gapLam_min hp he₁ hmin'
  have hE₂ := extreme_of_gapLam_max hp he₂ hmax'
  have hn₁ : ¬ SlopeCCW a e₁ b := hgap e₁ (hext hE₁)
  have hn₂ : ¬ SlopeCCW a e₂ b := hgap e₂ (hext hE₂)
  have hlt₁ : gapLam p e₁ < gapLam p r := by
    refine lt_of_le_of_ne (hmin' r hrS) fun h => hrne ?_
    rw [eq_of_gapLam_eq hp he₁.2 hrS.2 h] at hE₁
    exact hE₁
  have hlt₂ : gapLam p r < gapLam p e₂ := by
    refine lt_of_le_of_ne (hmax' r hrS) fun h => hrne ?_
    rw [eq_of_gapLam_eq hp hrS.2 he₂.2 h]
    exact hE₂
  have hnorm := normSq_pos_of_norm_eq_one hp
  have hdet : ∀ {x y : Plane →L[ℝ] ℝ}, x p = 1 → y p = 1 →
      (0 < complexDet (slopeNormal x) (slopeNormal y) ↔ gapLam p x < gapLam p y) := by
    intro x y hx hy
    have := gapLam_det hx hy
    constructor
    · intro h
      have h2 : 0 < complexDet (slopeNormal x) (slopeNormal y) * (p 0 ^ 2 + p 1 ^ 2) :=
        mul_pos h hnorm
      rw [this] at h2; linarith
    · intro h
      have h2 : 0 < complexDet (slopeNormal x) (slopeNormal y) * (p 0 ^ 2 + p 1 ^ 2) := by
        rw [this]; linarith
      exact (mul_pos_iff_of_pos_right hnorm).mp h2
  have hS₁ : IsSupporting μ e₁ := he₁.1
  have hS₂ : IsSupporting μ e₂ := he₂.1
  have hccw : SlopeCCW e₁ r e₂ :=
    slopeCCW_of_two_nonneg_normal_dets hS₁ hr hS₂
      (fun h => by rw [h] at hlt₁; exact lt_irrefl _ hlt₁)
      (fun h => by rw [h] at hlt₂; exact lt_irrefl _ hlt₂)
      (fun h => by rw [h] at hlt₁; exact lt_irrefl _ (hlt₁.trans hlt₂))
      ((hdet he₁.2 hrS.2).2 hlt₁).le ((hdet hrS.2 he₂.2).2 hlt₂).le
  have hlt₁₂ : gapLam p e₁ < gapLam p e₂ := hlt₁.trans hlt₂
  -- endpoints of the gap lie in `I_p`
  have hcyc1 : cyclicAngle (slopeNormal a).arg (slopeNormal r).arg (slopeNormal b).arg :=
    harb.2.2.2
  have hcyc3 : cyclicAngle (slopeNormal e₁).arg (slopeNormal r).arg (slopeNormal e₂).arg :=
    hccw.2.2.2
  have hcyc4 : ¬ cyclicAngle (slopeNormal a).arg (slopeNormal e₁).arg (slopeNormal b).arg :=
    fun h => hn₁ ⟨harb.1, slopeNormal_ne_zero_of_supporting hS₁, harb.2.2.1, h⟩
  have hcyc5 : ¬ cyclicAngle (slopeNormal a).arg (slopeNormal e₂).arg (slopeNormal b).arg :=
    fun h => hn₂ ⟨harb.1, slopeNormal_ne_zero_of_supporting hS₂, harb.2.2.1, h⟩
  have hSa : IsSupporting μ a := by
    obtain ⟨G, hG⟩ := ha
    exact isSupporting_of_isCanonicalFamily P hP μ hμ hG
  have hSb : IsSupporting μ b := by
    obtain ⟨G, hG⟩ := hb
    exact isSupporting_of_isCanonicalFamily P hP μ hμ hG
  have hn1 := slopeNormal_ne_zero_of_supporting hS₁
  have hn2 := slopeNormal_ne_zero_of_supporting hS₂
  have haI : a ∈ supportSet μ p := by
    rcases gapAff_cyc_closed_left hcyc1 hcyc3 hcyc4 with h | h | h
    · exact gapAff_mem_supportSet_of_ccw hp he₁ he₂ hlt₁₂ hSa
        ⟨hn1, slopeNormal_ne_zero_of_supporting hSa, hn2, h⟩
    · rw [supporting_eq_of_slopeNormal_arg_eq hSa hS₁ h]; exact he₁
    · rw [supporting_eq_of_slopeNormal_arg_eq hSa hS₂ h]; exact he₂
  have hbI : b ∈ supportSet μ p := by
    rcases gapAff_cyc_closed_right hcyc1 hcyc3 hcyc5 with h | h | h
    · exact gapAff_mem_supportSet_of_ccw hp he₁ he₂ hlt₁₂ hSb
        ⟨hn1, slopeNormal_ne_zero_of_supporting hSb, hn2, h⟩
    · rw [supporting_eq_of_slopeNormal_arg_eq hSb hS₁ h]; exact he₁
    · rw [supporting_eq_of_slopeNormal_arg_eq hSb hS₂ h]; exact he₂
  have hstep : ∀ {x y : Plane →L[ℝ] ℝ}, x p = 1 → y p = 1 → gapLam p x < gapLam p y →
      0 ≤ complexDet (slopeNormal x) (slopeNormal y) := fun hx hy h => ((hdet hx hy).2 h).le
  have hne' : ∀ {x y : ℝ}, x < y → x ≠ y := fun h => h.ne
  have hltne : ∀ {x y : Plane →L[ℝ] ℝ}, gapLam p x < gapLam p y → x ≠ y := fun h hxy => by
    rw [hxy] at h; exact lt_irrefl _ h
  rcases argCCW_two_pos_dets_of_ne_zero harb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have g1 := (hdet haI.2 hrS.2).1 h1
    have g2 := (hdet hrS.2 hbI.2).1 h2
    refine ⟨(gapLam p r - gapLam p a) / (gapLam p b - gapLam p a), ⟨?_, ?_⟩, ?_⟩
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
    · set t := (gapLam p r - gapLam p a) / (gapLam p b - gapLam p a) with ht
      have hr' : a + t • (b - a) = (1 - t) • a + t • b := by
        ext x; simp only [add_apply, smul_apply,
          sub_apply, smul_eq_mul]; ring
      have hv : ((1 - t) • a + t • b) p = 1 := by
        simp only [add_apply, smul_apply, smul_eq_mul,
          haI.2, hbI.2]; ring
      have hg : gapLam p ((1 - t) • a + t • b) = gapLam p r := by
        have hd0 : gapLam p b - gapLam p a ≠ 0 := by linarith
        rw [gapLam_add_smul, ht]
        field_simp
        ring
      rw [hr']
      exact (eq_of_gapLam_eq hp hv hrS.2 hg).symm
  · exfalso
    have g1 := (hdet hrS.2 hbI.2).1 h1
    have g2 := (hdet hbI.2 haI.2).1 h2
    have c := slopeCCW_of_two_nonneg_normal_dets hS₁ hSb hSa
      (hltne (by linarith)) (hltne g2) (hltne (by linarith))
      (hstep he₁.2 hbI.2 (by linarith)) (hstep hbI.2 haI.2 g2)
    exact hn₁ (ArgCCW.rotate (ArgCCW.rotate c))
  · exfalso
    have g1 := (hdet hbI.2 haI.2).1 h1
    have g2 := (hdet haI.2 hrS.2).1 h2
    have c := slopeCCW_of_two_nonneg_normal_dets hSb hSa hS₂
      (hltne g1) (hltne (by linarith)) (hltne (by linarith))
      (hstep hbI.2 haI.2 g1) (hstep haI.2 he₂.2 (by linarith))
    exact hn₂ (ArgCCW.rotate c)

private theorem gapAff_norm_toPlane_le (z : ℤ × ℤ) : ‖toPlane z‖ ≤ |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [toPlane, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ), sq_abs (z.1 : ℝ), sq_abs (z.2 : ℝ)]

private theorem gapAff_norm_le_of_mem_box {N : ℕ} {z : ℤ × ℤ} (hz : z ∈ boxFinset N) :
    ‖toPlane z‖ ≤ 2 * N := by
  simp only [boxFinset, Finset.mem_product, Finset.mem_Icc] at hz
  have h1 : |(z.1 : ℝ)| ≤ N := by
    rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
  have h2 : |(z.2 : ℝ)| ≤ N := by
    rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
  linarith [gapAff_norm_toPlane_le z]

theorem tendsto_sup_box_div_of_isLittleO_proof {B : ℤ × ℤ → ℤ × ℤ → ℝ} {r : Plane →L[ℝ] ℝ}
    (hB : Tendsto (fun z : ℤ × ℤ => |B 0 z - r (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)), |B 0 z - r (toPlane z)|) /
      (L m : ℝ)) atTop (𝓝 0) := by
  set g : ℤ × ℤ → ℝ := fun z => |B 0 z - r (toPlane z)| with hg
  -- the key estimate
  have key : ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ z ∈ boxFinset N, g z ≤ C + ε * (2 * N) := by
    intro ε hε
    have hev := (hB.eventually (Iio_mem_nhds hε))
    rw [Filter.eventually_cofinite] at hev
    set F : Set (ℤ × ℤ) := {z | ¬ (|B 0 z - r (toPlane z)| / ‖toPlane z‖ < ε)} ∪ {0} with hF
    have hFfin : F.Finite := hev.union (Set.finite_singleton _)
    refine ⟨∑ z ∈ hFfin.toFinset, g z, Finset.sum_nonneg fun z _ => abs_nonneg _, ?_⟩
    intro N z hz
    have hεN : 0 ≤ ε * (2 * N) := by positivity
    by_cases hzF : z ∈ F
    · have : g z ≤ ∑ z ∈ hFfin.toFinset, g z :=
        Finset.single_le_sum (f := g) (fun z _ => abs_nonneg _) (hFfin.mem_toFinset.2 hzF)
      linarith
    · have hlt : |B 0 z - r (toPlane z)| / ‖toPlane z‖ < ε := by
        by_contra hc
        exact hzF (Or.inl hc)
      have hz0 : z ≠ 0 := fun h => hzF (Or.inr h)
      have hpos : 0 < ‖toPlane z‖ := by
        rcases lt_or_eq_of_le (norm_nonneg (toPlane z)) with h | h
        · exact h
        · exfalso
          have h1 := AhlbergHoffman.Shape.abs_fst_le_norm_toPlane z
          have h2 := AhlbergHoffman.Shape.abs_snd_le_norm_toPlane z
          rw [← h] at h1 h2
          have e1 : z.1 = 0 := by exact_mod_cast abs_nonpos_iff.1 h1
          have e2 : z.2 = 0 := by exact_mod_cast abs_nonpos_iff.1 h2
          exact hz0 (Prod.ext e1 e2)
      have hnn : 0 ≤ ∑ z ∈ hFfin.toFinset, g z := Finset.sum_nonneg fun z _ => abs_nonneg _
      have h1 : g z < ε * ‖toPlane z‖ := by
        rw [div_lt_iff₀ hpos] at hlt; exact hlt
      have h2 := gapAff_norm_le_of_mem_box hz
      nlinarith
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨C, hC0, hC⟩ := key (δ / 16) (by positivity)
  have hLev : ∀ᶠ m in atTop, (C / (δ / 4) + 1 : ℝ) ≤ L m := by
    exact (tendsto_atTop.1 (tendsto_natCast_atTop_atTop.comp hL)) _
  obtain ⟨M, hM⟩ := eventually_atTop.1 hLev
  refine ⟨M, fun m hm => ?_⟩
  have hLm := hM m hm
  have hLpos : 0 < (L m : ℝ) := by
    have : 0 ≤ C / (δ / 4) := by positivity
    linarith
  have hsup : (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)), g z) ≤ C + δ / 16 * (2 * (3 * L m : ℕ)) := by
    have : Nonempty (boxFinset (3 * L m) : Set (ℤ × ℤ)) :=
      ⟨⟨0, Finset.mem_coe.2 (by simp only [boxFinset, Finset.mem_product, Finset.mem_Icc]; simp)⟩⟩
    exact ciSup_le fun z => hC _ z.1 z.2
  have hsup0 : 0 ≤ (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)), g z) :=
    Real.iSup_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsup0 hLpos.le), div_lt_iff₀ hLpos]
  have hCL : C < δ / 4 * L m := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < δ / 4)).1 (by linarith : C / (δ / 4) ≤ L m - 1)
    nlinarith
  push_cast at hsup
  have hX := mul_pos hδ hLpos
  have hfin : (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)), g z) < δ * L m := by
    exact lt_of_le_of_lt hsup (by nlinarith)
  exact hfin

end AhlbergHoffman.A2.PartD
