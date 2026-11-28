/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Colors
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Helpers for the bond transition area

The strict colour tests of the first two colours in terms of the offset `(s, t)`, and the Tonelli
computation of the integral of the indicator of a region under a continuous graph over a half plane
(Part II, Section 5.1 and (5.3)).
-/

public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.Faces

/-- Colour `0` is the strict winner at `w` exactly when `φb w - φa w < s` and `t < φa w - φd w`. -/
theorem coareaArea_isStrictColor_zero_iff (φa φb φd : ℤ × ℤ → ℝ) (s t : ℝ) (w : ℤ × ℤ) :
    IsStrictColor (offsetScores φa φb φd s t) 0 w ↔
      φb w - φa w < s ∧ t < φa w - φd w := by
  constructor
  · intro h
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    simp only [offsetScores_one_apply, offsetScores_zero_apply, offsetScores_two_apply] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ j hj
    fin_cases j <;> simp [offsetScores] at hj ⊢ <;> linarith

/-- Colour `1` is the strict winner at `w` exactly when `s < φb w - φa w` and
`t < φb w - φd w - s`. -/
theorem coareaArea_isStrictColor_one_iff (φa φb φd : ℤ × ℤ → ℝ) (s t : ℝ) (w : ℤ × ℤ) :
    IsStrictColor (offsetScores φa φb φd s t) 1 w ↔
      s < φb w - φa w ∧ t < φb w - φd w - s := by
  constructor
  · intro h
    have h1 := h 0 (by decide)
    have h2 := h 2 (by decide)
    simp only [offsetScores_one_apply, offsetScores_zero_apply, offsetScores_two_apply] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ j hj
    fin_cases j <;> simp [offsetScores] at hj ⊢ <;> linarith

/-- The volume of the region `{a < s < b, t₀ ≤ t < g s}` under a continuous graph. -/
theorem coareaArea_volume_region (a b t₀ : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
    volume {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 ∈ Ico t₀ (g p.1)} =
      ∫⁻ s in Ioo a b, ENNReal.ofReal (g s - t₀) := by
  classical
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 ∈ Ico t₀ (g p.1)} :=
    measurableSet_region_between_co (f := fun _ => t₀) (g := g) measurable_const hg.measurable
      measurableSet_Ioo
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have h : (fun s : ℝ => volume {t : ℝ | s ∈ Ioo a b ∧ t ∈ Ico t₀ (g s)}) =
      (Ioo a b).indicator fun s => ENNReal.ofReal (g s - t₀) := by
    funext s
    rw [indicator_apply]
    split_ifs with hs
    · have hx : {t : ℝ | s ∈ Ioo a b ∧ t ∈ Ico t₀ (g s)} = Ico t₀ (g s) := by
        ext t; simp [hs]
      simp only [hx, Real.volume_Ico]
    · have hx : {t : ℝ | s ∈ Ioo a b ∧ t ∈ Ico t₀ (g s)} = ∅ := by
        ext t; simp [hs]
      simp only [hx, measure_empty]
  simp only [preimage_ofPred_eq]
  rw [h, lintegral_indicator measurableSet_Ioo]

/-- The indicator of the region `{a < s < b, t < g s}` is integrable over the half plane `t₀ ≤ t`,
with integral the interval integral of the height above `t₀`. -/
theorem coareaArea_indicator_region (a b t₀ : ℝ) (hab : a ≤ b) (g : ℝ → ℝ) (hg : Continuous g)
    (hge : ∀ s ∈ Ioo a b, t₀ ≤ g s) :
    IntegrableOn (indicator {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 < g p.1} (fun _ => (1 : ℝ)))
        {p : ℝ × ℝ | t₀ ≤ p.2} ∧
      ∫ p in {p : ℝ × ℝ | t₀ ≤ p.2},
        indicator {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 < g p.1} (fun _ => (1 : ℝ)) p =
        ∫ s in a..b, (g s - t₀) := by
  have hM : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 < g p.1} :=
    (measurable_fst measurableSet_Ioo).inter
      (measurableSet_lt measurable_snd (hg.measurable.comp measurable_fst))
  have hS : MeasurableSet {p : ℝ × ℝ | t₀ ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have hset : {p : ℝ × ℝ | t₀ ≤ p.2} ∩ {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 < g p.1} =
      {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 ∈ Ico t₀ (g p.1)} := by
    ext p; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ico]; tauto
  have hvol : volume {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 ∈ Ico t₀ (g p.1)} =
      ENNReal.ofReal (∫ s in Ioo a b, (g s - t₀)) := by
    rw [coareaArea_volume_region a b t₀ g hg]
    symm
    refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
    · exact ((hg.sub continuous_const).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · exact (ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall fun s hs => sub_nonneg.mpr (hge s hs))
  have hfin : volume ({p : ℝ × ℝ | t₀ ≤ p.2} ∩ {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 < g p.1}) < ⊤ := by
    rw [hset, hvol]; exact ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · unfold IntegrableOn
    rw [integrable_indicator_iff hM]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply hM, inter_comm]
    exact hfin.ne
  · rw [setIntegral_indicator hM, setIntegral_const]
    simp only [smul_eq_mul, mul_one, measureReal_def, hset, hvol]
    rw [ENNReal.toReal_ofReal]
    · rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    · exact setIntegral_nonneg measurableSet_Ioo fun s hs => sub_nonneg.mpr (hge s hs)

end AhlbergHoffman.A2.Faces
