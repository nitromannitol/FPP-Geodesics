/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.R413.Lowering.HighEdges
public import AhlbergHoffman.Strict.Statements.Percolation.HalfLeBondCriticalProb
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.CrossingEstimate
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.LoweringThresholds
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.LongCrossingAuxScale

/-!
# Long crossings are rare

Source: Part I, Section 4 (the crossing of length n = s^3: lowering with theta = C s / n, (C) and (4.1)).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Long crossings are rare** (Part I, Section 4). Under the broader law, at every direction `u = (1, b)`,
`|b| ≤ 1`, the probability of the narrow crossing event `E(s, s^3)` (cost below `m₀ s^3 + K s`, `K = 100(1 + |a₋| + |a₊|)`)
tends to zero as `s → ∞` along all integers. -/
theorem tendsto_measure_crossingEvent_pow_three (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (b : ℝ) (hb : |b| ≤ 1) :
    Tendsto (fun s : ℕ => P (crossingEvent (μ.1 (R413.dirVec b)) b (R413.constK (R413.aLeft μ.1 b) (R413.aRight μ.1 b)) s (s ^ 3))) atTop (𝓝 0) := by
  -- thresholds for the finite decrease (`exists_thresholds_of_atom_lt_half`)
  obtain ⟨F, hF, hiid, hatom⟩ := hP.exists_atom_lt_half
  obtain ⟨aLo, bHi, hab, hpL, hpc, -⟩ := exists_thresholds_of_atom_lt_half F hatom
  have hK0 : 0 ≤ R413.constK (R413.aLeft μ.1 b) (R413.aRight μ.1 b) + 16 * |R413.aRight μ.1 b| + 1 := by
    have := R413.constK_ge (R413.aLeft μ.1 b) (R413.aRight μ.1 b)
    positivity
  -- the physical probability (`exists_forall_measure_exists_isLPath_defect_lt_le` with `a = a₊`, `R = 8`, `ε = 1`, columns `0` and `s ^ 3`)
  have hfast : Tendsto (fun s : ℕ => P (R413.fastEvent (μ.1 (R413.dirVec b)) (R413.aRight μ.1 b) b 1 8 1 s (s ^ 3)))
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨s₀, hs₀⟩ := exists_forall_measure_exists_isLPath_defect_lt_le P hP μ hμ b hb (R413.aRight μ.1 b)
      (Or.inr rfl) 8 1 (by norm_num) one_pos δ hδ
    filter_upwards [eventually_ge_atTop s₀] with s hs
    refine le_trans (measure_mono ?_) (hs₀ s hs 0 ((s ^ 3 : ℕ) : ℤ))
    rintro ω ⟨z, l, hz, h0, hl, hD, hc⟩
    exact ⟨z, l, hz, h0, hl, fun k hk => (hD k hk).2.2, hc⟩
  -- the one-scale estimate along `n = s ^ 3`
  have hcross := LongCrossingAux.tendsto_measure_crossEvent_pow_three hiid hK0 hab hpL.ne' hpc hfast
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcross (fun _ => bot_le)
    fun s => measure_mono (crossingEvent_subset_crossEvent _ _ _ s (s ^ 3))

end AhlbergHoffman.Ordinary
