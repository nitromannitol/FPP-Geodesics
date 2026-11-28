/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.PhasedGauge
public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedPieceLinks
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.NegativePart

@[expose] public noncomputable section
open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Improvement
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The bound of a sum of row values by the cost of consecutive crossings, with the cost of a
crossing written through the effective endpoint gauges, for `phasedCost`,
`phasedRowValue` and `phasedEffectiveGauge` throughout. No phase-free datum enters.
The raw crossing competitors and their shared occurrences are unchanged. -/
theorem phased_sum_rowValue_le (I : Run P p S) (w : WorldKey) (j k : ℤ) (ω : I.Ω)
    (m : ℕ) (u Q : ℕ → ℝ)
    (c : ∀ ν : ℕ, ν < m → Links.Crossing I w (j + ν) ((k : ℝ) / I.plan.phaseSize) ω)
    (hleft : ∀ ν (hν : ν < m), (c ν hν).leftOccurrence = u ν)
    (hright : ∀ ν (hν : ν < m), (c ν hν).rightOccurrence = u (ν + 1))
    (hcost : ∀ ν (hν : ν < m),
      ((metricGraphWalkCost (Gauges.environment I w ω) (c ν hν).path : ℝ) -
        I.f.h (walkPoint (Links.wall I w (j + ν + 1) ω) (c ν hν).rightOccurrence -
          walkPoint (Links.wall I w (j + ν) ω) (c ν hν).leftOccurrence)) = Q ν) :
    (∑ ν ∈ range m, phasedRowValue hPF hp hMoment hμ I w (j + ν) k ω / I.β) ≤
      ((∑ ν ∈ range m, Q ν) -
        phasedEffectiveGauge hPF hp hMoment hμ I w (j + m) ((k : ℝ) / I.plan.phaseSize) ω (u m) +
        phasedEffectiveGauge hPF hp hMoment hμ I w j ((k : ℝ) / I.plan.phaseSize) ω (u 0)) / I.β := by
  -- the phased cost with the effective endpoint gauges
  have hcostEq (j' : ℤ) (row : ℝ) (d : Links.Crossing I w j' row ω) :
      phasedCost hPF hp hMoment hμ I w j' row ω d =
        ((metricGraphWalkCost (Gauges.environment I w ω) d.path : ℝ) -
          I.f.h (walkPoint (Links.wall I w (j' + 1) ω) d.rightOccurrence -
            walkPoint (Links.wall I w j' ω) d.leftOccurrence)) -
        phasedEffectiveGauge hPF hp hMoment hμ I w (j' + 1) row ω d.rightOccurrence +
        phasedEffectiveGauge hPF hp hMoment hμ I w j' row ω d.leftOccurrence := by
    unfold phasedCost phasedEffectiveGauge
    dsimp only [P2.rawOccurrenceCost]
    ring
  -- the phased row value is at most the cost of any crossing
  have hle (j' : ℤ) (row : ℝ) (d : Links.Crossing I w j' row ω) :
      (phasedInfimum hPF hp hMoment hμ I w j' row ω).toReal ≤
        phasedCost hPF hp hMoment hμ I w j' row ω d := by
    have h := iInf_le (fun d : Links.Crossing I w j' row ω =>
      (phasedCost hPF hp hMoment hμ I w j' row ω d : EReal)) d
    change phasedInfimum hPF hp hMoment hμ I w j' row ω ≤
      (phasedCost hPF hp hMoment hμ I w j' row ω d : EReal) at h
    have ht : phasedInfimum hPF hp hMoment hμ I w j' row ω ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) h
    have hb : phasedInfimum hPF hp hMoment hμ I w j' row ω ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
        (Proofs.PilotPorts.lower_le_phasedInfimum hPF hp hMoment hμ I w j' row ω)
    rw [← EReal.coe_toReal ht hb] at h
    exact EReal.coe_le_coe_iff.mp h
  let g (ν : ℕ) := phasedEffectiveGauge hPF hp hMoment hμ I w (j + ν)
    ((k : ℝ) / I.plan.phaseSize) ω (u ν)
  have ht := Geometry.piece_cost_telescope Q g m
  have hb : (∑ ν ∈ range m, phasedRowValue hPF hp hMoment hμ I w (j + ν) k ω / I.β) ≤
      ∑ ν ∈ range m, (Q ν - g (ν + 1) + g ν) / I.β := by
    apply sum_le_sum
    intro ν hν
    have hν' := mem_range.mp hν
    have hc : phasedRowValue hPF hp hMoment hμ I w (j + ν) k ω / I.β ≤
        phasedCost hPF hp hMoment hμ I w (j + ν) ((k : ℝ) / I.plan.phaseSize) ω (c ν hν') / I.β :=
      div_le_div_of_nonneg_right (hle (j + ν) _ (c ν hν')) I.β_pos.le
    rw [hcostEq, hcost ν hν', hleft ν hν', hright ν hν'] at hc
    have hj : j + (ν : ℤ) + 1 = j + (ν + 1 : ℕ) := by push_cast; ring
    simpa only [g, hj] using hc
  simp_rw [← sum_div] at hb ⊢
  rw [ht] at hb
  simpa only [g, Nat.cast_zero, add_zero] using hb

end AhlbergHoffman.Strict.R415.Closure
