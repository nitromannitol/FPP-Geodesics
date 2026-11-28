/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Mean.Moment

/-!
# Uniform `L^p` bound for the Busemann ratios

The cocycle `B` is dominated by the passage time, so `B(0, n z) / n` is bounded in `L^{2+ε}`
uniformly in `n`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux.Mean

theorem tn_unit_lt_top {P : Measure Config} [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 < ε) (hm : ∀ e : Edge, ∫⁻ ω, (ω e : ℝ≥0∞) ^ (2 + ε) ∂P < ∞) :
    tn (ENNReal.ofReal (2 + ε)) P (1, 0) < ⊤ ∧ tn (ENNReal.ofReal (2 + ε)) P (0, 1) < ⊤ := by
  have key : ∀ (e : Edge) (y : ℤ × ℤ),
      (∀ ω : Config, (passageTime ω 0 y : ℝ) ≤ (ω e : ℝ)) →
      tn (ENNReal.ofReal (2 + ε)) P y < ⊤ := by
    intro e y hle
    have hw := memLp_weight hε hm e
    have : MemLp (fun ω : Config => (passageTime ω 0 y : ℝ)) (ENNReal.ofReal (2 + ε)) P :=
      hw.of_le_mul (c := 1) (aesm_T P 0 y) (Filter.Eventually.of_forall fun ω => by
        simpa [Real.norm_of_nonneg (NNReal.coe_nonneg _)] using hle ω)
    exact this.eLpNorm_lt_top
  refine ⟨key (hEdge 0) _ fun ω => ?_, key (vEdge 0) _ fun ω => ?_⟩
  · have := passageTime_le_hEdge ω 0
    rw [zero_add] at this
    exact_mod_cast this
  · have := passageTime_le_vEdge ω 0
    rw [zero_add] at this
    exact_mod_cast this

end AhlbergHoffman.A2.PartB.CornerFlux.Mean
