/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Selection.CheapEvents
public import AhlbergHoffman.Strict.MI.Selection.Competitor

/-!
# Mean length of a selected clipped geodesic

A selected geodesic either costs more than `ε` per edge, in which case the competitor cost
controls its length, or it witnesses all the cheap-path events up to its length. Integrating and
summing the cheap tail gives the bound, uniformly in the clipping level.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

/-- The pointwise comparison used to integrate the selected length. -/
theorem selected_length_le_cost_add_cheapLength {ω : Config} {M : ℝ≥0∞} {ε : ℝ}
    (hε : 0 < ε) {z : ℤ × ℤ} {path : grid.Walk 0 z}
    (hpath : IsSelectedGeodesic ω M path) (competitor : grid.Walk 0 z) :
    (path.length : ℝ≥0∞) ≤ ENNReal.ofReal ((walkCost ω competitor : ℝ) / ε) +
      cheapLength M ε ω := by
  by_cases hcheap : clippedWalkCost ω M path ≤ ε * path.length
  · exact (length_le_cheapLength path hpath.1 hcheap).trans le_add_self
  · have hlen : (path.length : ℝ) ≤ (walkCost ω competitor : ℝ) / ε := by
      rw [le_div_iff₀ hε, mul_comm]
      exact (lt_of_not_ge hcheap).le.trans
        ((hpath.2.1 competitor).trans (clippedWalkCost_le_walkCost ω M competitor))
    calc (path.length : ℝ≥0∞) = ENNReal.ofReal (path.length : ℝ) := by simp
      _ ≤ ENNReal.ofReal ((walkCost ω competitor : ℝ) / ε) := ENNReal.ofReal_le_ofReal hlen
      _ ≤ _ := le_self_add

/-- An explicit mean-length estimate, with the cheap-path constants kept visible. -/
theorem lintegral_selected_length_le {P : Measure Config} {F : Measure ℝ≥0}
    (hPF : IsIIDWeights P F) (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F)
    {M : ℝ≥0∞} {ε C c : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ m : ℕ, 1 ≤ m → P (cheapPathEvent M ε m) ≤
      ENNReal.ofReal (C * Real.exp (-c * m)))
    {z : ℤ × ℤ} {γ : Config → grid.Walk 0 z}
    (hγ : ∀ᵐ ω ∂P, IsSelectedGeodesic ω M (γ ω)) (competitor : grid.Walk 0 z) :
    ∫⁻ ω, ((γ ω).length : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal ((competitor.length : ℝ) * meanWeight F / ε +
        C / (1 - Real.exp (-c))) := by
  have hcost : Integrable (fun ω => (walkCost ω competitor : ℝ) / ε) P :=
    (integrable_walkCost hPF hF competitor).div_const ε
  have hcost0 : ∀ᵐ ω ∂P, 0 ≤ (walkCost ω competitor : ℝ) / ε :=
    ae_of_all _ fun _ => div_nonneg (NNReal.coe_nonneg _) hε.le
  have hden : 0 < 1 - Real.exp (-c) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  calc
    ∫⁻ ω, ((γ ω).length : ℝ≥0∞) ∂P ≤
        ∫⁻ ω, ENNReal.ofReal ((walkCost ω competitor : ℝ) / ε) + cheapLength M ε ω ∂P :=
      lintegral_mono_ae (hγ.mono fun ω hω => selected_length_le_cost_add_cheapLength hε hω competitor)
    _ = (∫⁻ ω, ENNReal.ofReal ((walkCost ω competitor : ℝ) / ε) ∂P) +
        ∫⁻ ω, cheapLength M ε ω ∂P :=
      lintegral_add_left ((AhlbergHoffman.Shape.measurable_walkCost competitor).coe_nnreal_real.div_const
        ε).ennreal_ofReal _
    _ ≤ ENNReal.ofReal ((competitor.length : ℝ) * meanWeight F / ε) +
        ENNReal.ofReal (C / (1 - Real.exp (-c))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hcost hcost0, integral_div,
        integral_walkCost hPF hF]
      exact add_le_add le_rfl (lintegral_cheapLength_le hC hc hbound)
    _ = _ := (ENNReal.ofReal_add
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun t => NNReal.coe_nonneg t)) hε.le)
      (div_nonneg hC hden.le)).symm

end AhlbergHoffman.Strict.MI
