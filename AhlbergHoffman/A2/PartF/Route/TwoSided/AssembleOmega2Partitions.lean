/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Finset.Prod
/-!
# Finite cut partitions
Source lines 384–387: adjacent intervals are disjoint, and their lengths sum to
at most the length of the original bin. Repeated cuts are removed by finite sets.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
namespace TwoSidedAux

/-- The adjacent pairs among the first `n` cuts. -/
noncomputable def adjacentCutPairs (qs : ℕ → Slope) (n : ℕ) : Finset (Slope × Slope) := by
  classical
  exact (((Finset.range n).image qs).product ((Finset.range n).image qs)).filter
    (fun p => Chart.r p.1 < Chart.r p.2 ∧
      ∀ i < n, ¬ (Chart.r p.1 < Chart.r (qs i) ∧ Chart.r (qs i) < Chart.r p.2))

/-- Membership expresses adjacency in the initial list. -/
theorem mem_adjacentCutPairs {qs : ℕ → Slope} {n : ℕ} {p : Slope × Slope} :
    p ∈ adjacentCutPairs qs n ↔
      ∃ a < n, ∃ b < n, qs a = p.1 ∧ qs b = p.2 ∧ Chart.r p.1 < Chart.r p.2 ∧
        ∀ i < n, ¬ (Chart.r p.1 < Chart.r (qs i) ∧ Chart.r (qs i) < Chart.r p.2) := by
  classical
  unfold adjacentCutPairs
  rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨a, ha, he⟩, ⟨b, hb, hf⟩⟩, hp⟩
    exact ⟨a, ha, b, hb, he, hf, hp⟩
  · rintro ⟨a, ha, b, hb, he, hf, hp⟩
    exact ⟨⟨⟨a, ha, he⟩, ⟨b, hb, hf⟩⟩, hp⟩

/-- Distinct adjacent intervals in coordinate space do not overlap. -/
theorem adjacentCutPairs_pairwiseDisjoint {qs : ℕ → Slope} {n : ℕ}
    (hinj : ∀ i j, Chart.r (qs i) = Chart.r (qs j) → qs i = qs j) :
    Set.PairwiseDisjoint (↑(adjacentCutPairs qs n) : Set (Slope × Slope))
      (fun p => Set.Ioo (Chart.r p.1) (Chart.r p.2)) := by
  intro p hp q hq hpq
  obtain ⟨a, ha, b, hb, hpa, hpb, hpord, hpgap⟩ := mem_adjacentCutPairs.mp hp
  obtain ⟨c, hc, d, hd, hqc, hqd, hqord, hqgap⟩ := mem_adjacentCutPairs.mp hq
  apply Set.disjoint_left.mpr
  intro x hxp hxq
  have hl : Chart.r p.1 = Chart.r q.1 := by
    rcases lt_trichotomy (Chart.r p.1) (Chart.r q.1) with h | h | h
    · exact False.elim (hpgap c hc ⟨hqc ▸ h, by rw [hqc]; linarith only [hxq.1, hxp.2]⟩)
    · exact h
    · exact False.elim (hqgap a ha ⟨hpa ▸ h, by rw [hpa]; linarith only [hxp.1, hxq.2]⟩)
  have hr : Chart.r p.2 = Chart.r q.2 := by
    rcases lt_trichotomy (Chart.r p.2) (Chart.r q.2) with h | h | h
    · apply False.elim
      apply hqgap b hb
      rw [hpb]
      exact ⟨by linarith only [hl, hpord], h⟩
    · exact h
    · apply False.elim
      apply hpgap d hd
      rw [hqd]
      exact ⟨by linarith only [hl, hqord], h⟩
  apply hpq
  apply Prod.ext
  · exact hpa.symm.trans ((hinj a c (by rw [hpa, hqc]; exact hl)).trans hqc)
  · exact hpb.symm.trans ((hinj b d (by rw [hpb, hqd]; exact hr)).trans hqd)

/-- The sum of the adjacent coordinate lengths is bounded by the original length. -/
theorem adjacentCutPairs_sum_width_le {μ : PlaneNorm} {J : Chart} {α β : Slope}
    {qs : ℕ → Slope} (hmem : ∀ i, qs i ∈ J.closedBin μ α β)
    (hinj : ∀ i j, Chart.r (qs i) = Chart.r (qs j) → qs i = qs j) (n : ℕ) :
    ∑ p ∈ adjacentCutPairs qs n, ENNReal.ofReal (Chart.r p.2 - Chart.r p.1) ≤
      ENNReal.ofReal (Chart.r β - Chart.r α) := by
  rw [← Real.volume_Ioo]
  calc
    _ = volume (⋃ p ∈ adjacentCutPairs qs n, Set.Ioo (Chart.r p.1) (Chart.r p.2)) := by
      rw [measure_biUnion_finset (adjacentCutPairs_pairwiseDisjoint hinj)
        (fun _ _ => measurableSet_Ioo)]
      simp only [Real.volume_Ioo]
    _ ≤ volume (Set.Ioo (Chart.r α) (Chart.r β)) := by
      apply measure_mono
      intro x hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      obtain ⟨hp, hx⟩ := mem_iUnion.mp hp
      obtain ⟨a, _, b, _, hpa, hpb, _, _⟩ := mem_adjacentCutPairs.mp hp
      have ha := (hmem a).2.1
      have hb := (hmem b).2.2
      rw [hpa] at ha
      rw [hpb] at hb
      exact ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩

end TwoSidedAux
end AhlbergHoffman.A2.PartF
