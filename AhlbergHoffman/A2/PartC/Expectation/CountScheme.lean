/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.Probability
public import AhlbergHoffman.A2.PartC.Expectation.FinalLimit

/-! # The expectation count scheme gives the limit zero -/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

open MeasureTheory Filter
open scoped Topology ENNReal Classical

theorem expectation_tendsto_zero_of_count_scheme {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ M : ℕ, 36 / ε < M ∧
      ∃ (I F : Fin M → ℕ → Set Ω) (E : ℕ → Set Ω) (e : ℕ → ℝ≥0∞),
        Tendsto e atTop (𝓝 0) ∧
        (∀ i k, MeasurableSet (I i k)) ∧ (∀ i k, MeasurableSet (F i k)) ∧
        (∀ k, MeasurableSet (E k)) ∧
        (∀ i k, P (A k) ≤ P (I i k) + ENNReal.ofReal (2 * ε) + e k) ∧
        (∀ k, P (E k)ᶜ ≤ ENNReal.ofReal ε + e k) ∧
        (∀ i, Tendsto (fun k => P (F i k)) atTop (𝓝 0)) ∧
        ∀ᶠ k in atTop, ∀ᵐ ω ∂P,
          (Finset.univ.filter fun i => ω ∈ I i k ∧ ω ∈ E k ∧ ω ∉ F i k).card ≤ 36) :
    Tendsto (fun k => P (A k)) atTop (𝓝 0) := by
  have key : Tendsto (fun k => (P (A k)).toReal) atTop (𝓝 0) := by
    refine expectationFinal_tendsto_zero _ (fun k => ENNReal.toReal_nonneg) ?_
    intro ε hε hε1 δ hδ
    obtain ⟨M, hM, I, F, E, e, he, hI, hF, hE, hlow, hEc, hFt, hcard⟩ := h ε hε hε1
    have hMpos : (0 : ℝ) < M := lt_trans (div_pos (by norm_num) hε) hM
    have hM1 : (1 : ℝ) ≤ M := by
      have : 0 < M := by exact_mod_cast hMpos
      exact_mod_cast this
    have hsum : Tendsto (fun k => ∑ i, P (F i k)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ => hFt i)
    have hd : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 8) := ENNReal.ofReal_pos.2 (by linarith)
    have h1 := he.eventually (gt_mem_nhds hd)
    have h2 := hsum.eventually (gt_mem_nhds hd)
    filter_upwards [hcard, h1, h2] with k hk hek0 hsk0
    have hb := expectation_combined_prob_bound P (A k) (fun i => I i k) (fun i => F i k) (E k) 36
      (ENNReal.ofReal (2 * ε) + e k) (fun i => hI i k) (fun i => hF i k) (hE k)
      (fun i => by rw [← add_assoc]; exact hlow i k) hk
    simp only [Fintype.card_fin] at hb
    have hek : e k ≠ ∞ := ne_top_of_lt (hek0.trans ENNReal.ofReal_lt_top)
    have hsk : ∑ i, P (F i k) ≠ ∞ := ne_top_of_lt (hsk0.trans ENNReal.ofReal_lt_top)
    have hfin : ∀ x, P x ≠ ∞ := fun x => measure_ne_top P x
    have hb' := ENNReal.toReal_mono (by
      refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ?_⟩, hsk⟩
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hek⟩, hfin _⟩)) hb
    have hek' : (e k).toReal ≤ δ / 8 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hek0.le
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    have hsk' : (∑ i, P (F i k)).toReal ≤ δ / 8 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsk0.le
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    have hE' : (P (E k)ᶜ).toReal ≤ ε + (e k).toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hek⟩) (hEc k)
      rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hek, ENNReal.toReal_ofReal hε.le] at this
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _,
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hek⟩, hfin _⟩)⟩) hsk,
      ENNReal.toReal_add (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hek⟩, hfin _⟩)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hek⟩) (hfin _),
      ENNReal.toReal_add ENNReal.ofReal_ne_top hek, ENNReal.toReal_ofReal (by linarith)] at hb'
    simp only [ENNReal.toReal_natCast] at hb'
    have hf0 : 0 ≤ (∑ i, P (F i k)).toReal := ENNReal.toReal_nonneg
    have := expectationFinal_count_bound (M := M) (ε := ε) (a := (P (A k)).toReal)
      (e := (P (E k)ᶜ).toReal) (f := (∑ i, P (F i k)).toReal) (δ := (e k).toReal)
      (δ' := (e k).toReal) hε hM (by push_cast at hb'; nlinarith [mul_nonneg (sub_nonneg.2 hM1) hf0]) hE'
    linarith
  have := (ENNReal.tendsto_toReal_iff (fun k => measure_ne_top P (A k))
    (ENNReal.zero_ne_top)).1 (by simpa using key)
  exact this
end AhlbergHoffman.A2.PartC
