/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Chart.DomainLocal

/-!
# Two-sided accumulation away from complementary interval endpoints

The compact interval argument underlying the choice of chart endpoints.
All statements here are deterministic.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF.ChartAux

theorem exists_both_sides_of_not_mem {K E : Set ℝ} {L t : ℝ}
    (hK : IsCompact K) (h0 : 0 ∈ K) (hL : L ∈ K)
    (hdense : K ⊆ closure E)
    (hgap : ∀ a ∈ K, ∀ b ∈ K, a < b → (∀ z ∈ K, z ∉ Ioo a b) →
      a ∈ E ∧ b ∈ E)
    (ht : t ∈ K) (htE : t ∉ E) (ht0 : 0 < t) (htL : t < L)
    {ε : ℝ} (hε : 0 < ε) :
    (∃ a ∈ E, t - ε < a ∧ a < t) ∧ ∃ b ∈ E, t < b ∧ b < t + ε := by
  have hleft : ∃ a ∈ K, t - ε < a ∧ a < t := by
    by_contra h
    have hnone : ∀ a ∈ K, ¬ (t - ε < a ∧ a < t) := by
      simpa only [not_exists, not_and] using h
    let M := K ∩ Iic (max 0 (t - ε))
    have hM : IsCompact M := hK.inter_right isClosed_Iic
    have hMne : M.Nonempty := ⟨0, h0, le_max_left _ _⟩
    obtain ⟨a, ha, hmax⟩ := hM.exists_isMaxOn hMne continuous_id.continuousOn
    have hat : a < t := lt_of_le_of_lt ha.2 (max_lt ht0 (by linarith))
    have hno : ∀ z ∈ K, z ∉ Ioo a t := by
      intro z hz hzt
      by_cases hzM : z ≤ max 0 (t - ε)
      · exact (not_le_of_gt hzt.1) (hmax ⟨hz, hzM⟩)
      · exact hnone z hz ⟨lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hzM), hzt.2⟩
    exact htE (hgap a ha.1 t ht hat hno).2
  have hright : ∃ b ∈ K, t < b ∧ b < t + ε := by
    by_contra h
    have hnone : ∀ b ∈ K, ¬ (t < b ∧ b < t + ε) := by
      simpa only [not_exists, not_and] using h
    let M := K ∩ Ici (min L (t + ε))
    have hM : IsCompact M := hK.inter_right isClosed_Ici
    have hMne : M.Nonempty := ⟨L, hL, min_le_left _ _⟩
    obtain ⟨b, hb, hmin⟩ := hM.exists_isMinOn hMne continuous_id.continuousOn
    have htb : t < b := lt_of_lt_of_le (lt_min htL (by linarith)) hb.2
    have hno : ∀ z ∈ K, z ∉ Ioo t b := by
      intro z hz hzt
      by_cases hzM : min L (t + ε) ≤ z
      · exact (not_le_of_gt hzt.2) (hmin ⟨hz, hzM⟩)
      · exact hnone z hz ⟨hzt.1, lt_of_lt_of_le (lt_of_not_ge hzM) (min_le_right _ _)⟩
    exact htE (hgap t ht b hb.1 htb hno).1
  constructor
  · obtain ⟨a, ha, haI⟩ := hleft
    obtain ⟨a', ha'I, ha'E⟩ := mem_closure_iff.mp (hdense ha)
      (Ioo (t - ε) t) isOpen_Ioo haI
    exact ⟨a', ha'E, ha'I⟩
  · obtain ⟨b, hb, hbI⟩ := hright
    obtain ⟨b', hb'I, hb'E⟩ := mem_closure_iff.mp (hdense hb)
      (Ioo t (t + ε)) isOpen_Ioo hbI
    exact ⟨b', hb'E, hb'I⟩

end AhlbergHoffman.A2.PartF.ChartAux
