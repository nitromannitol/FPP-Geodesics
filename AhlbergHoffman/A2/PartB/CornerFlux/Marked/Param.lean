/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Change of parameter for a bounded positive speed

If `m` is measurable with `c ≤ m ≤ d` on `(0, ℓ)` and `r t = ∫₀ᵗ m` maps `[0, ℓ]` onto `[0, ℓ']`,
then `r` pushes the measure `m dt` on `(0, ℓ)` to Lebesgue measure on `(0, ℓ')`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux.Marked

section Param

variable {ℓ ℓ' c d : ℝ} {m r : ℝ → ℝ}

theorem ae_Ioc_of_ae_Ioo {p : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 ℓ), p t) : ∀ᵐ t ∂volume.restrict (Ioc 0 ℓ), p t := by
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h

theorem integrableOn_of_bounds (hm : Measurable m)
    (hbd : ∀ᵐ t ∂volume.restrict (Ioo 0 ℓ), c ≤ m t ∧ m t ≤ d) :
    IntegrableOn m (Ioc 0 ℓ) := by
  have h := ae_Ioc_of_ae_Ioo hbd
  refine Measure.integrableOn_of_bounded (M := max |c| |d|) (by simp) hm.aestronglyMeasurable ?_
  filter_upwards [h] with t ht
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs ht.1 ht.2

theorem sub_ge_of_bounds (hm : Measurable m)
    (hbd : ∀ᵐ t ∂volume.restrict (Ioo 0 ℓ), c ≤ m t ∧ m t ≤ d)
    (hrdef : ∀ t ∈ Icc 0 ℓ, r t = ∫ x in (0 : ℝ)..t, m x)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ ℓ) :
    c * (t - s) ≤ r t - r s := by
  have hI := integrableOn_of_bounds hm hbd
  have hint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ ℓ → IntervalIntegrable m volume a b := by
    intro a b ha hab hb
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hI.mono_set (Ioc_subset_Ioc ha hb)
  have h0s := hint le_rfl hs (hst.trans ht)
  have h0t := hint le_rfl (hs.trans hst) ht
  have hst' := hint hs hst ht
  rw [hrdef t ⟨hs.trans hst, ht⟩, hrdef s ⟨hs, hst.trans ht⟩,
    intervalIntegral.integral_interval_sub_left h0t h0s]
  have hae := ae_Ioc_of_ae_Ioo hbd
  have hae' : ∀ᵐ x ∂volume.restrict (Ioc s t), c ≤ m x := by
    refine ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) ?_
    filter_upwards [hae] with x hx using hx.1
  have hae'' : ∀ᵐ x ∂volume.restrict (Icc s t), c ≤ m x := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have := intervalIntegral.integral_mono_ae_restrict hst (f := fun _ => c) (g := m)
    intervalIntegrable_const hst' hae''
  simpa [mul_comm] using this

theorem Ioo_inter_Iic_ae (a b u : ℝ) :
    (Ioo a b ∩ Iic u : Set ℝ) =ᵐ[volume] Ioc a (min b u) := by
  have h : (Ioo a b ∩ Iic u : Set ℝ) =ᵐ[volume] (Ioc a b ∩ Iic u : Set ℝ) :=
    Ioo_ae_eq_Ioc.inter (ae_eq_refl _)
  have heq : (Ioc a b ∩ Iic u : Set ℝ) = Ioc a (min b u) := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Iic, le_min_iff]
    tauto
  rw [heq] at h
  exact h

theorem map_param_withDensity (hℓ : 0 < ℓ) (hc : 0 < c) (hm : Measurable m) (hr : Measurable r)
    (hbd : ∀ᵐ t ∂volume.restrict (Ioo 0 ℓ), c ≤ m t ∧ m t ≤ d)
    (hrdef : ∀ t ∈ Icc 0 ℓ, r t = ∫ x in (0 : ℝ)..t, m x)
    (hlen : r ℓ = ℓ') (himg : r '' Icc 0 ℓ = Icc 0 ℓ') :
    Measure.map r ((volume.restrict (Ioo 0 ℓ)).withDensity (fun t => ENNReal.ofReal (m t))) =
      volume.restrict (Ioo 0 ℓ') := by
  have hsub := fun {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ ℓ) =>
    sub_ge_of_bounds hm hbd hrdef hs hst ht
  have hmono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ ℓ → r s ≤ r t := by
    intro s t hs hst ht
    have := hsub hs hst ht
    nlinarith [mul_nonneg hc.le (sub_nonneg.2 hst)]
  have hstrict : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ ℓ → r s < r t := by
    intro s t hs hst ht
    have := hsub hs hst.le ht
    nlinarith [mul_pos hc (sub_pos.2 hst)]
  have hr0 : r 0 = 0 := by
    rw [hrdef 0 ⟨le_rfl, hℓ.le⟩]
    simp
  have hℓ'pos : 0 < ℓ' := by
    rw [← hlen]
    have := hstrict (le_rfl : (0 : ℝ) ≤ 0) hℓ le_rfl
    linarith
  have hI : IntegrableOn m (Ioo 0 ℓ) :=
    (integrableOn_of_bounds hm hbd).mono_set Ioo_subset_Ioc_self
  have : IsFiniteMeasure
      ((volume.restrict (Ioo 0 ℓ)).withDensity (fun t => ENNReal.ofReal (m t))) :=
    isFiniteMeasure_withDensity_ofReal hI.2
  refine Measure.ext_of_Iic _ _ (fun u => ?_)
  rw [Measure.map_apply hr measurableSet_Iic, withDensity_apply _ (hr measurableSet_Iic),
    Measure.restrict_restrict (hr measurableSet_Iic), Measure.restrict_apply measurableSet_Iic]
  by_cases hu : u < 0
  · have h1 : r ⁻¹' Iic u ∩ Ioo 0 ℓ = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false,
        not_and]
      intro hru h0 hl
      have := hstrict (le_rfl : (0 : ℝ) ≤ 0) h0 hl.le
      linarith
    have h2 : Iic u ∩ Ioo 0 ℓ' = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro ht h0 _
      linarith
    rw [h1, h2]
    simp
  · push Not at hu
    have hu' : min u ℓ' ∈ r '' Icc 0 ℓ := by
      rw [himg]
      exact ⟨le_min hu hℓ'pos.le, min_le_right _ _⟩
    obtain ⟨tu, htu, hru⟩ := hu'
    have hset : r ⁻¹' Iic u ∩ Ioo 0 ℓ = Ioo 0 ℓ ∩ Iic tu := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo]
      constructor
      · rintro ⟨hru', ht⟩
        refine ⟨ht, ?_⟩
        by_contra hlt
        push Not at hlt
        have h1 := hstrict htu.1 hlt ht.2.le
        have h2 : r t ≤ ℓ' := hlen ▸ hmono ht.1.le ht.2.le le_rfl
        have h3 : r t ≤ min u ℓ' := le_min hru' h2
        linarith
      · rintro ⟨ht, htt⟩
        refine ⟨?_, ht⟩
        have h1 : r t ≤ r tu := by
          rcases htt.lt_or_eq with h | h
          · exact (hstrict ht.1.le h htu.2).le
          · rw [h]
        exact h1.trans (hru ▸ min_le_left _ _)
    have hae : (Ioo 0 ℓ ∩ Iic tu : Set ℝ) =ᵐ[volume] Ioc 0 tu := by
      have := Ioo_inter_Iic_ae 0 ℓ tu
      rwa [min_eq_right htu.2] at this
    have hL : (∫⁻ x in r ⁻¹' Iic u ∩ Ioo 0 ℓ, ENNReal.ofReal (m x)) = ENNReal.ofReal (r tu) := by
      rw [hset, setLIntegral_congr hae, hrdef tu htu, intervalIntegral.integral_of_le htu.1,
        ofReal_integral_eq_lintegral_ofReal]
      · exact (integrableOn_of_bounds hm hbd).mono_set (Ioc_subset_Ioc le_rfl htu.2)
      · have := ae_Ioc_of_ae_Ioo hbd
        exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl htu.2)
          (by filter_upwards [this] with x hx using hc.le.trans hx.1)
    rw [hL, hru, inter_comm, measure_congr (Ioo_inter_Iic_ae 0 ℓ' u), Real.volume_Ioc, min_comm,
      sub_zero]

end Param

end AhlbergHoffman.A2.PartB.CornerFlux.Marked
