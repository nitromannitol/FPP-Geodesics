/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.Cone

/-! # One transverse cone cutoff for both central wedges

The two direction arcs lie in opposite strict half-planes. The cutoff
and its event are chosen before any finite list of transverse marks.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartC

theorem expectation_exists_double_cone_cutoff (P : Measure Config) [IsProbabilityMeasure P]
    (am ap ae bm bp be : Config → ℕ → ℤ × ℤ)
    (ham : ∀ i, Measurable fun ω => am ω i) (hap : ∀ i, Measurable fun ω => ap ω i)
    (hbm : ∀ i, Measurable fun ω => bm ω i) (hbp : ∀ i, Measurable fun ω => bp ω i)
    {ξ : ℤ × ℤ} {A B : Set Plane}
    (hAs : A ⊆ Metric.sphere (0 : Plane) 1) (hAc : IsCompact A) (hAk : IsConnected A)
    (hBs : B ⊆ Metric.sphere (0 : Plane) 1) (hBc : IsCompact B) (hBk : IsConnected B)
    (hneg : ∀ z ∈ A, bracketPairing ξ z < 0)
    (hpos : ∀ z ∈ B, 0 < bracketPairing ξ z)
    (hgooda : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ am ω ∈ rays ω 0 ∧ ap ω ∈ rays ω 0 ∧
      ae ω ∈ rays ω 0 ∧ (am ω = ap ω ∨ EndsCCW (ap ω) (ae ω) (am ω)) ∧
      dir (am ω) ⊆ A ∧ dir (ap ω) ⊆ A ∧ Disjoint (dir (ae ω)) A)
    (hgoodb : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ bm ω ∈ rays ω 0 ∧ bp ω ∈ rays ω 0 ∧
      be ω ∈ rays ω 0 ∧ (bm ω = bp ω ∨ EndsCCW (bp ω) (be ω) (bm ω)) ∧
      dir (bm ω) ⊆ B ∧ dir (bp ω) ⊆ B ∧ Disjoint (dir (be ω)) B)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ Q : Set Config,
      MeasurableSet Q ∧ P Qᶜ ≤ ε ∧ ∀ ω ∈ Q, ∀ z : ℤ × ℤ,
        (ω ∈ bracketWedgeTest am ap z ∨ ω ∈ bracketWedgeTest bm bp z) →
          (ℓ : ℝ) ≤ ‖toPlane z‖ → c * ‖toPlane z‖ < |(dotZ ξ z : ℝ)| := by
  have hhalf : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hneg' : ∀ z ∈ A, 0 < bracketPairing (-ξ) z := by
    intro z hz
    rw [bracketPairing_neg_left]
    exact neg_pos.mpr (hneg z hz)
  obtain ⟨ca, hca, la, hla, Qa, hQam, hQa, hconeA⟩ :=
    expectation_exists_cone_cutoff P am ap ae ham hap hAs hAc hAk hneg' hgooda hhalf
  obtain ⟨cb, hcb, lb, hlb, Qb, hQbm, hQb, hconeB⟩ :=
    expectation_exists_cone_cutoff P bm bp be hbm hbp hBs hBc hBk hpos hgoodb hhalf
  let Q := Qa ∩ Qb
  have hQ : P Qᶜ ≤ ε := calc
    P Qᶜ = P (Qaᶜ ∪ Qbᶜ) := by
      change P ((Qa ∩ Qb)ᶜ) = P (Qaᶜ ∪ Qbᶜ)
      rw [compl_inter]
    _ ≤ P Qaᶜ + P Qbᶜ := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hQa hQb
    _ = ε := ENNReal.add_halves ε
  refine ⟨min ca cb, lt_min hca hcb, max la lb, hla.trans (le_max_left _ _),
    Q, hQam.inter hQbm, hQ, ?_⟩
  intro ω hω z hmem hz
  rcases hmem with ha | hb
  · have hla' : (la : ℝ) ≤ ‖toPlane z‖ :=
      (Nat.cast_le.mpr (le_max_left la lb)).trans hz
    have hpair := hconeA ω hω.1 z ha hla'
    rw [dotZ_neg_left, Int.cast_neg] at hpair
    exact ((mul_le_mul_of_nonneg_right (min_le_left ca cb) (norm_nonneg _)).trans_lt hpair).trans_le
      (neg_le_abs _)
  · have hlb' : (lb : ℝ) ≤ ‖toPlane z‖ :=
      (Nat.cast_le.mpr (le_max_right la lb)).trans hz
    have hpair := hconeB ω hω.2 z hb hlb'
    exact ((mul_le_mul_of_nonneg_right (min_le_right ca cb) (norm_nonneg _)).trans_lt hpair).trans_le
      (le_abs_self _)

end AhlbergHoffman.A2.PartC
