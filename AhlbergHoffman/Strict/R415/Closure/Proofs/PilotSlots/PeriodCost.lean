/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.Carrier
public import AhlbergHoffman.Strict.R415.Recipes.Output.OnWorld
import Mathlib.Tactic

/-! # Finite period means of the aligned output

The whole-block identity of the aligned output record, with its local charges equal to the aligned
charges almost surely, writes each period cost as `β` times a charge plus two endpoint remainders
and an `h`-displacement over one period. The remainders are bounded by the charges and cut gauges
of a window of bounded span and a displacement bound, and the displacements by the tracking
bound. So the period cost is dominated by an integrable function
(`integrable_roadPeriodCost_of_whole`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Each period cost of the aligned output is integrable**, from a measurable walk, integrable
charges and cut gauges, the local charge identity and a tracking bound. -/
theorem integrable_alignedPeriodCost_of (I : Run P p S) (R : ℕ) (hR : 64 ≤ R) (M : ℝ)
    (o : Fin 2)
    (hmeas : Measurable fun ω => (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω).1)
    (hcharge : ∀ j, Integrable (Closure.Output.alignedCharge hPF hp hMoment hμ R I M o j) (I.Q F))
    (hgauge : ∀ j, Integrable (Closure.Improvement.cutGauge hPF hp hMoment hμ I o j) (I.Q F))
    (hlocal : ∀ᵐ ω ∂I.Q F, ∀ j,
      (Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).localCharge I.f.h
          (World.weights ω) (fun i => Closure.Improvement.cutGauge hPF hp hMoment hμ I o i ω)
          I.β j =
        Closure.Output.alignedCharge hPF hp hMoment hμ R I M o j ω)
    (C : ℝ)
    (htrack : ∀ᵐ ω ∂I.Q F, ∀ u : ℝ,
      ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
          walkPoint (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω) u -
        (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω).1.2 u •
          outputDirection I.plan.g o)‖ ≤ C)
    (i : ℤ) :
    Integrable (fun ω => roadPeriodCost (World.weights ω)
      (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω) i) (I.Q F) := by
  have hn : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n.pos
  have hR' : Measurable fun ω => Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω :=
    hmeas.subtype_mk
  refine integrable_roadPeriodCost_of_whole (I.Q F) I.f.h World.weights
    (fun ω => Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω)
    (fun ω => (Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).partition)
    (fun ω k => (Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).anchor k)
    (fun ω j => Closure.Improvement.cutGauge hPF hp hMoment hμ I o j ω)
    (fun ω j => Closure.Output.alignedCharge hPF hp hMoment hμ R I M o j ω) I.β
    (dispBound R I.f.h I.plan.g.frame (I.n : ℝ) (outputDirection I.plan.g o) C)
    (‖I.f.h‖ * ((I.n : ℝ) * (2 * ‖(I.plan.g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * C +
      1 * ‖outputDirection I.plan.g o‖)))
    (clusterLength R + 2 * clusterMargin R + 1)
    World.measurable_weights hR' hcharge hgauge
    (fun ω k => (Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).carrier.clock_anchor k) ?_
    (fun ω j => outputPartition_span R _ _ _ j) ?_ ?_ i
  · filter_upwards [hlocal] with ω hω k
    have hw := (Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).carrier.whole_cost I.f.h
      (World.weights ω) (fun j => Closure.Improvement.cutGauge hPF hp hMoment hμ I o j ω) I.β
      I.β_pos.ne' k
    rw [Finset.sum_congr rfl fun j _ => hω j] at hw
    exact hw
  · filter_upwards [htrack] with ω hω i'
    exact (Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).carrier.disp_le_of_tracking I.f.h
      I.plan.g.frame hn _ _ hω i'
  · filter_upwards [htrack] with ω hω i'
    set W := Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω
    have hT : |W.1.2 (cutParameter W ((i' + 1 : ℤ) : ℝ)) - W.1.2 (cutParameter W i')| ≤ 1 := by
      rw [P1.clock_cutParameter, P1.clock_cutParameter]
      push_cast
      rw [add_sub_cancel_left, abs_one]
    have hw := norm_walkPoint_sub_le_of_tracking I.plan.g.frame hn _ _ W hω _ _ 1 hT
    calc |I.f.h (walkPoint W (cutParameter W ((i' + 1 : ℤ) : ℝ)) -
            walkPoint W (cutParameter W i'))| ≤
          ‖I.f.h‖ * ‖walkPoint W (cutParameter W ((i' + 1 : ℤ) : ℝ)) -
            walkPoint W (cutParameter W i')‖ := by
          simpa only [Real.norm_eq_abs] using I.f.h.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (norm_nonneg _)

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots
