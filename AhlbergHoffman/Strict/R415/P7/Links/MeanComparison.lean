/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P7.Links.ExtractionData

/-! # Capped means from the extracted master comparison

Integrating the positive lower
bound on the common good event is equivalent to the Markov
contradiction. The loss may be an outer measurable supremum; no
measurability of a chosen piece inventory is needed by this comparison.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.Strict.R415.P7

/-- A positive pointwise charge on an event of probability at least one
half cannot have expectation smaller than half that charge. -/
theorem charge_le_twice_expectation {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (G : Set Ω) (hG : MeasurableSet G)
    (hprob : ENNReal.ofReal (1/2 : ℝ) ≤ Q G) (L : Ω → ℝ≥0∞)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpoint : ∀ ω ∈ G, ENNReal.ofReal a ≤ L ω)
    (hmean : (∫⁻ ω, L ω ∂Q) ≤ ENNReal.ofReal b) : a ≤ 2*b := by
  have hi : ENNReal.ofReal a * Q G ≤ ∫⁻ ω, L ω ∂Q := by
    rw [← lintegral_indicator_const hG]
    apply lintegral_mono
    intro ω
    by_cases hω : ω ∈ G
    · simpa only [Set.indicator_of_mem hω] using hpoint ω hω
    · simp only [Set.indicator_of_notMem hω]
      exact zero_le
  have hc : ENNReal.ofReal (a*(1/2)) ≤ ENNReal.ofReal b := by
    rw [ENNReal.ofReal_mul ha]
    exact (mul_le_mul' le_rfl hprob).trans (hi.trans hmean)
  have hr := (ENNReal.ofReal_le_ofReal_iff hb).1 hc
  linarith only [hr]

/-- Intersecting the geometric event and the simultaneous row event
retains probability at least one half. -/
theorem measure_inter_compl_ge_half {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (G B : Set Ω)
    (hG : MeasurableSet G) (hB : MeasurableSet B)
    (hpG : Q Gᶜ ≤ ENNReal.ofReal (1/4 : ℝ))
    (hpB : Q B ≤ ENNReal.ofReal (1/4 : ℝ)) :
    ENNReal.ofReal (1/2 : ℝ) ≤ Q (G ∩ Bᶜ) := by
  let E := G ∩ Bᶜ
  have hE : MeasurableSet E := hG.inter hB.compl
  have hbad : Q Eᶜ ≤ ENNReal.ofReal (1/2 : ℝ) := by
    have heq : Eᶜ = Gᶜ ∪ B := by ext ω; simp only [E, mem_compl_iff, mem_inter_iff,
      mem_union, not_and_or, not_not]
    rw [heq]
    apply (measure_union_le _ _).trans
    have h := add_le_add hpG hpB
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1/4)
      (by norm_num : (0 : ℝ) ≤ 1/4)] at h
    have he : (1/4 : ℝ)+1/4 = 1/2 := by norm_num
    rwa [he] at h
  have hbad' : Q.real Eᶜ ≤ 1/2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    norm_num only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/2)] at h
    exact h
  have hsum : Q.real E + Q.real Eᶜ = 1 := by
    rw [measureReal_def,measureReal_def,← ENNReal.toReal_add (measure_ne_top Q _)
      (measure_ne_top Q _),measure_add_measure_compl hE,measure_univ,ENNReal.toReal_one]
  have hgood : (1/2 : ℝ) ≤ Q.real E := by linarith only [hsum,hbad']
  calc _ ≤ ENNReal.ofReal (Q.real E) := ENNReal.ofReal_le_ofReal hgood
       _ = _ := ENNReal.ofReal_toReal (measure_ne_top Q _)

/-- The P6 raw sum/tunnel clauses and the P7 row comparison are explicit.
This is a numerical implication, not an existence theorem for extraction.
The loss is charged on the whole common good event. -/
theorem mean_le_of_master_rows {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (G : Set Ω) (hG : MeasurableSet G)
    (hprob : ENNReal.ofReal (1/2 : ℝ) ≤ Q G) (L : Ω → ℝ≥0∞)
    {N c ζ ε m J M T : ℝ} (hN : 0 < N) (hc : 0 < c) (hζ : 0 < ζ)
    (hε : 0 ≤ ε) (hsmall : 4*ε < c*ζ)
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hT : 0 ≤ T) (q : ℕ)
    (hmean : (∫⁻ ω, L ω ∂Q) ≤ ENNReal.ofReal (ε*N))
    (hextract : ∀ ω ∈ G, ∃ k, ∃ D : PieceData k,
      D.Valid q ∧ c*N ≤ D.linkCount ∧ D.totalCost ≤ ε*N ∧
      (D.linkCount : ℝ)*m-ε*N ≤ D.cappedSum J M ∧
      ENNReal.ofReal (D.loss J M T q) ≤ L ω) : m ≤ ζ := by
  by_contra! hbad
  have hm : 0 < m := hζ.trans hbad
  have ha : 0 ≤ (c*ζ-2*ε)*N := by
    have hpos : 0 < c*ζ-2*ε := by linarith only [hsmall, hε]
    exact mul_nonneg hpos.le hN.le
  have hpoint (ω : Ω) (hω : ω ∈ G) : ENNReal.ofReal ((c*ζ-2*ε)*N) ≤ L ω := by
    obtain ⟨k,D,hD,hlen,hcost,hrow,hloss⟩ := hextract ω hω
    have hmaster := D.cappedSum_le_cost_add_loss hD hJ hM hT
    have hlen' := mul_le_mul_of_nonneg_right hlen hm.le
    have hm' := mul_le_mul_of_nonneg_left hbad.le (mul_nonneg hc.le hN.le)
    have hlower : (c*ζ-2*ε)*N ≤ D.loss J M T q := by
      nlinarith only [hmaster,hcost,hrow,hlen',hm']
    exact (ENNReal.ofReal_le_ofReal hlower).trans hloss
  have h := charge_le_twice_expectation Q G hG hprob L ha
    (mul_nonneg hε hN.le) hpoint hmean
  have hcancel : c*ζ ≤ 4*ε := by nlinarith only [h, hN]
  exact hsmall.not_ge hcancel

end AhlbergHoffman.Strict.R415.P7
