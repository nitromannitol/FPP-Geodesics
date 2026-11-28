/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Order
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A real coordinate for the countable selected end order

The sum of positive weights of the selected ends strictly below a given end
identifies coalescing representatives and strictly orders distinct selected
ends. This coordinate only encodes order; the final parameter is variation.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Classical

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- A numerical coordinate on the selected end order cut at `E`. -/
noncomputable def endRank (E : Ray) (σ : ℕ → Ray) (g : Ray) : ℝ :=
  ∑' n : ℕ, if EndsCCW E (σ n) g then ((1 : ℝ) / 2) ^ n else 0

theorem summable_endRank (E : Ray) (σ : ℕ → Ray) (g : Ray) :
    Summable (fun n : ℕ => if EndsCCW E (σ n) g then ((1 : ℝ) / 2) ^ n else 0) := by
  apply summable_geometric_two.of_nonneg_of_le
  · intro n
    split_ifs <;> first | exact le_rfl | positivity
  · intro n
    split_ifs <;> first | exact le_rfl | positivity

theorem endRank_nonneg (E : Ray) (σ : ℕ → Ray) (g : Ray) : 0 ≤ endRank E σ g := by
  apply tsum_nonneg
  intro n
  split_ifs <;> first | exact le_rfl | positivity

theorem endRank_le_two (E : Ray) (σ : ℕ → Ray) (g : Ray) : endRank E σ g ≤ 2 := by
  rw [← tsum_geometric_two]
  apply (summable_endRank E σ g).tsum_le_tsum _ summable_geometric_two
  intro n
  split_ifs <;> first | exact le_rfl | positivity

/-- The rank is nondecreasing in the end order. -/
theorem endRank_le_of_endsCCW {E g h : Ray} (σ : ℕ → Ray)
    (hgh : EndsCCW E g h) : endRank E σ g ≤ endRank E σ h := by
  apply (summable_endRank E σ g).tsum_le_tsum _ (summable_endRank E σ h)
  intro n
  by_cases hn : EndsCCW E (σ n) g
  · simp only [ite_eq_left hn, ite_eq_left (endsCCW_cut_trans hn hgh), le_refl]
  · simp only [ite_eq_right hn]
    split_ifs <;> positivity

/-- The weight of the lower selected end makes the rank strictly increasing. -/
theorem endRank_lt_of_endsCCW {E : Ray} {σ : ℕ → Ray} {i j : ℕ}
    (hij : EndsCCW E (σ i) (σ j)) : endRank E σ (σ i) < endRank E σ (σ j) := by
  apply (summable_endRank E σ (σ i)).tsum_lt_tsum (i := i) _ _
    (summable_endRank E σ (σ j))
  · intro n
    by_cases hn : EndsCCW E (σ n) (σ i)
    · simp only [ite_eq_left hn, ite_eq_left (endsCCW_cut_trans hn hij), le_refl]
    · simp only [ite_eq_right hn]
      split_ifs <;> positivity
  · have hself : ¬ EndsCCW E (σ i) (σ i) := fun h => h.not_swap h
    simp only [ite_eq_right hself, ite_eq_left hij]
    positivity

/-- Coalescing representatives have the same rank. -/
theorem endRank_eq_of_coalesce {E g h : Ray} (σ : ℕ → Ray) (hc : Coalesce g h) :
    endRank E σ g = endRank E σ h := by
  apply tsum_congr
  intro n
  have hn := cut_order_congr_coalesce (E := E)
    (show Coalesce (σ n) (σ n) from ⟨0, 0, fun _ => rfl⟩) hc
  rw [hn]

/-- On selected geodesic ends away from the cut, rank equality means coalescence. -/
theorem endRank_eq_iff_coalesce {ω : Config} (hω : IsMetricConfig ω)
    {E : Ray} {σ : ℕ → Ray} (hE : E ∈ rays ω (E 0))
    (hσ : ∀ n, σ n ∈ rays ω (σ n 0))
    (hnc : ∀ n, ¬ Coalesce E (σ n)) (i j : ℕ) :
    endRank E σ (σ i) = endRank E σ (σ j) ↔ Coalesce (σ i) (σ j) := by
  constructor
  · intro heq
    rcases coalesce_or_cut_order hω hE (hσ i) (hσ j) (hnc i) (hnc j) with hc | h | h
    · exact hc
    · exact (ne_of_lt (endRank_lt_of_endsCCW h) heq).elim
    · exact (ne_of_lt (endRank_lt_of_endsCCW h) heq.symm).elim
  · exact endRank_eq_of_coalesce σ

/-- The real rank represents precisely the selected end order. -/
theorem endRank_lt_iff_endsCCW {ω : Config} (hω : IsMetricConfig ω)
    {E : Ray} {σ : ℕ → Ray} (hE : E ∈ rays ω (E 0))
    (hσ : ∀ n, σ n ∈ rays ω (σ n 0))
    (hnc : ∀ n, ¬ Coalesce E (σ n)) (i j : ℕ) :
    endRank E σ (σ i) < endRank E σ (σ j) ↔ EndsCCW E (σ i) (σ j) := by
  constructor
  · intro hlt
    rcases coalesce_or_cut_order hω hE (hσ i) (hσ j) (hnc i) (hnc j) with hc | h | h
    · exact (ne_of_lt hlt (endRank_eq_of_coalesce σ hc)).elim
    · exact h
    · exact (not_lt_of_ge (endRank_le_of_endsCCW σ h) hlt).elim
  · exact endRank_lt_of_endsCCW

theorem endRank_selected_lt_two (E : Ray) (σ : ℕ → Ray) (i : ℕ) :
    endRank E σ (σ i) < 2 := by
  rw [← tsum_geometric_two]
  apply (summable_endRank E σ (σ i)).tsum_lt_tsum (i := i) _ _ summable_geometric_two
  · intro n
    dsimp only
    split_ifs <;> first | exact le_rfl | positivity
  · have hself : ¬ EndsCCW E (σ i) (σ i) := fun h => h.not_swap h
    simp only [ite_eq_right hself]
    positivity

/-- An end with a selected predecessor has strictly positive rank. -/
theorem endRank_pos_of_endsCCW {E g : Ray} {σ : ℕ → Ray} {i : ℕ}
    (hi : EndsCCW E (σ i) g) : 0 < endRank E σ g := by
  have hle := (summable_endRank E σ g).le_tsum i (fun n _ => by
    split_ifs <;> positivity)
  rw [ite_eq_left hi] at hle
  exact (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) i).trans_le hle

/-- Cofinality at the left boundary gives rank convergence to zero. -/
theorem tendsto_endRank_zero {E : Ray} {σ gs : ℕ → Ray}
    (h : ∀ i, ∀ᶠ n in atTop, ¬ EndsCCW E (σ i) (gs n)) :
    Tendsto (fun n => endRank E σ (gs n)) atTop (𝓝 0) := by
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun n i => if EndsCCW E (σ i) (gs n) then ((1 : ℝ) / 2) ^ i else 0)
    (g := fun _ => (0 : ℝ)) summable_geometric_two
    (fun i => tendsto_const_nhds.congr' ((h i).mono fun n hn =>
      (ite_eq_right hn).symm))
    (Eventually.of_forall fun n i => by
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · rw [norm_zero]
        positivity)
  simpa only [endRank, tsum_zero] using ht

/-- Cofinality at the right boundary gives rank convergence to the total weight. -/
theorem tendsto_endRank_two {E : Ray} {σ gs : ℕ → Ray}
    (h : ∀ i, ∀ᶠ n in atTop, EndsCCW E (σ i) (gs n)) :
    Tendsto (fun n => endRank E σ (gs n)) atTop (𝓝 2) := by
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun n i => if EndsCCW E (σ i) (gs n) then ((1 : ℝ) / 2) ^ i else 0)
    (g := fun i => ((1 : ℝ) / 2) ^ i) summable_geometric_two
    (fun i => tendsto_const_nhds.congr' ((h i).mono fun n hn =>
      (ite_eq_left hn).symm))
    (Eventually.of_forall fun n i => by
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · rw [norm_zero]
        positivity)
  simpa only [endRank, tsum_geometric_two] using ht

/-- The coordinate is measurable because it is a countable sum of measurable
strict end-comparison indicators. -/
theorem measurable_endRank {Ω : Type*} [MeasurableSpace Ω]
    {E g : Ω → Ray} {σ : Ω → ℕ → Ray}
    (hE : Measurable E) (hg : Measurable g) (hσ : ∀ n, Measurable (fun ω => σ ω n)) :
    Measurable (fun ω => endRank (E ω) (σ ω) (g ω)) := by
  apply Measurable.tsum
  intro n
  exact measurable_const.ite (Transfer.measurableSet_endsCCW hE (hσ n) hg) measurable_const

end AhlbergHoffman.A2.PartB.CornerFlux
