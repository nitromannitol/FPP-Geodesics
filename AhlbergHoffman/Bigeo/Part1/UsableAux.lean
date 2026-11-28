/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Usable
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Topology.Order.IsLUB

/-!
# Usable thresholds for an atomless probability law

For an atomless probability measure on `ℝ≥0` there are thresholds `a₀ < b₀` with `ν (Iic a₀) > 0` and
`ν (Iio b₀) < 1/64` (used by `exists_usableThresholds`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part1

theorem exists_isUsableThresholds_of_atomless (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ∀ x : ℝ≥0, F {x} = 0) : ∃ a₀ b₀ : ℝ≥0, IsUsableThresholds F a₀ b₀ := by
  set S : Set ℝ≥0 := {t | 0 < F (Iic t)} with hS
  have hne : S.Nonempty := by
    have h := tendsto_measure_Iic_atTop F
    rw [measure_univ] at h
    obtain ⟨t, ht⟩ := (h.eventually (lt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))).exists
    exact ⟨t, ht⟩
  set a := sInf S with ha
  have hlt : ∀ t < a, F (Iic t) = 0 := by
    intro t ht
    by_contra h
    exact absurd (csInf_le (OrderBot.bddBelow S) (pos_iff_ne_zero.2 h : 0 < F (Iic t))) (not_le.2 ht)
  have hIio : F (Iio a) = 0 := by
    rcases eq_or_lt_of_le (bot_le : (0:ℝ≥0) ≤ a) with h0 | hpos
    · rw [← h0]; simp
    · obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' hpos
      have hsub : Iio a ⊆ ⋃ n, Iic (u n) := by
        intro x hx
        have := (hlim.eventually (lt_mem_nhds (show x < a from hx))).exists
        obtain ⟨n, hn⟩ := this
        exact mem_iUnion.2 ⟨n, le_of_lt hn⟩
      refine measure_mono_null hsub (measure_iUnion_null fun n => hlt _ (hu n).2)
  have hIic : F (Iic a) = 0 := by
    have : Iic a ⊆ Iio a ∪ {a} := fun x hx => by
      rcases lt_or_eq_of_le (mem_Iic.1 hx) with h | h
      · exact Or.inl h
      · exact Or.inr (mem_singleton_iff.2 h)
    exact measure_mono_null this (measure_union_null hIio (hF a))
  have hT := tendsto_measure_biInter_gt (μ := F) (a := a) (s := fun r => Iic r)
    (fun r _ => measurableSet_Iic.nullMeasurableSet) (fun i j _ hij => Iic_subset_Iic.2 hij)
    ⟨a + 1, by simp, measure_ne_top _ _⟩
  have hI : (⋂ r > a, Iic r) = Iic a := by
    ext x
    simp only [mem_iInter, mem_Iic, gt_iff_lt]
    constructor
    · intro h
      by_contra hx
      obtain ⟨r, h1, h2⟩ := exists_between (not_le.1 hx)
      exact absurd (h r h1) (not_le.2 h2)
    · intro h r hr; exact h.trans hr.le
  rw [hI, hIic] at hT
  obtain ⟨r, hr⟩ := ((hT.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 / 64 by simp))).and
    self_mem_nhdsWithin).exists
  obtain ⟨hr1, hr2 : a < r⟩ := hr
  obtain ⟨a₀, h1, h2⟩ := exists_between hr2
  obtain ⟨s, hs, hsa⟩ := exists_lt_of_csInf_lt hne h1
  refine ⟨a₀, r, h2, lt_of_lt_of_le hs (measure_mono (Iic_subset_Iic.2 hsa.le)), ?_⟩
  exact lt_of_le_of_lt (measure_mono Iio_subset_Iic_self) hr1

end AhlbergHoffman.Bigeo.Part1
