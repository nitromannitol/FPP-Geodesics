/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.LinkMeasurability
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.NegativePart
import Mathlib.Tactic

/-! # Integrable negative parts of the phased links

The integrability of the normalized negative part of the link, for the phased links. The phased cost of a
crossing is `Links.cost` plus the crossing-independent change of the two center gauges. Each phased
center gauge is integrable: it is the interpolated wall gauge of integrable phased marked gauges at
the center, whose clock is deterministically bounded
(`LinkCoding.integrable_wall_interpolatedGauge_of_clock_bound`). Hence `lowerCost` plus that change
is an integrable lower bound of every phased crossing cost, which bounds the negative part of the
phased infimum, also when the class is empty.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The phased center gauge of a wall is integrable, given integrable phased gauges. -/
theorem integrable_phasedCenterGauge (I : Run P p S)
    (hint : ∀ l : I.Λ, Integrable (Closure.Improvement.phasedGauge hPF hp hMoment hμ I l) (I.Q F))
    (w : WorldKey) (j : ℤ) (row : ℝ) :
    Integrable (fun ω => Closure.Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I w j ω
      (Links.center I w j row ω)) (I.Q F) := by
  obtain ⟨M, hM⟩ := Recipes.Integrator.LinkCoding.exists_center_window_clock_bound I w j row
  exact Recipes.Integrator.LinkCoding.integrable_wall_interpolatedGauge_of_clock_bound hPF I w j
    I.f.h (fun k => Closure.Improvement.phasedGauge hPF hp hMoment hμ I
      (w, Gauges.wallCopy I w j, k, 0))
    (fun _ => measurable_phasedGauge hPF hp hMoment hμ I _) (fun _ => hint _)
    (Links.center I w j row) (Recipes.Integrator.LinkCoding.measurable_center I w j row) M
    (fun ω => (hM ω).1)

/-- The crossing-independent change of the center gauges. -/
def centerCorrection (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) : ℝ :=
  (Closure.Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I w j ω
        (Links.center I w j row ω) -
      Links.interpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω)) -
    (Closure.Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I w (j + 1) ω
        (Links.center I w (j + 1) row ω) -
      Links.interpolatedGauge hPF hp hMoment hμ I w (j + 1) ω (Links.center I w (j + 1) row ω))

theorem integrable_centerCorrection (I : Run P p S)
    (hint : ∀ l : I.Λ, Integrable (Closure.Improvement.phasedGauge hPF hp hMoment hμ I l) (I.Q F))
    (w : WorldKey) (j : ℤ) (row : ℝ) :
    Integrable (centerCorrection hPF hp hMoment hμ I w j row) (I.Q F) :=
  ((integrable_phasedCenterGauge hPF hp hMoment hμ I hint w j row).sub
      (Recipes.Integrator.LinkCoding.integrable_centerGauge hPF hp hMoment hμ I w j row)).sub
    ((integrable_phasedCenterGauge hPF hp hMoment hμ I hint w (j + 1) row).sub
      (Recipes.Integrator.LinkCoding.integrable_centerGauge hPF hp hMoment hμ I w (j + 1) row))

theorem lower_le_phasedInfimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    ((Links.lowerCost hPF hp hMoment hμ I w j row ω +
        centerCorrection hPF hp hMoment hμ I w j row ω : ℝ) : EReal) ≤
      Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω :=
  le_iInf fun c => by
    rw [phasedCost_eq]
    exact EReal.coe_le_coe_iff.mpr (by
      have := Links.lowerCost_le_cost hPF hp hMoment hμ I w j row ω c
      unfold centerCorrection
      linarith)

theorem negative_toReal_phasedInfimum_le (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ)
    (ω : I.Ω) :
    max (-(Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω).toReal) 0 ≤
      max (-(Links.lowerCost hPF hp hMoment hμ I w j row ω +
        centerCorrection hPF hp hMoment hμ I w j row ω)) 0 := by
  by_cases ht : Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω = ⊤
  · rw [ht, EReal.toReal_top, neg_zero, max_self]
    exact le_max_right _ _
  · have hl := lower_le_phasedInfimum hPF hp hMoment hμ I w j row ω
    have hb : Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hl
    rw [← EReal.coe_toReal ht hb] at hl
    exact max_le_max (neg_le_neg (EReal.coe_le_coe_iff.mp hl)) le_rfl

theorem integrable_negative_toReal_phasedInfimum (I : Run P p S)
    (hint : ∀ l : I.Λ, Integrable (Closure.Improvement.phasedGauge hPF hp hMoment hμ I l) (I.Q F))
    (w : WorldKey) (j : ℤ) (row : ℝ) :
    Integrable (fun ω =>
      max (-(Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω).toReal) 0)
      (I.Q F) := by
  have hi := ((Recipes.Integrator.LinkCoding.integrable_lowerCost hPF hp hMoment hμ I w j row).add
    (integrable_centerCorrection hPF hp hMoment hμ I hint w j row)).neg.sup (integrable_const 0)
  have hm := (measurable_toReal_phasedInfimum hPF hp hMoment hμ I w j row).neg.max
    (measurable_const (a := (0 : ℝ)))
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact negative_toReal_phasedInfimum_le hPF hp hMoment hμ I w j row ω

theorem integrable_negative_phasedX_raw (I : Run P p S)
    (hint : ∀ l : I.Λ, Integrable (Closure.Improvement.phasedGauge hPF hp hMoment hμ I l) (I.Q F))
    (a : Fin (I.plan.links : ℕ)) (i : ℤ) :
    Integrable (fun ω => max (-(Closure.Improvement.phasedX hPF hp hMoment hμ I a i ω)) 0)
      (I.Q F) :=
  integrable_negative_toReal_phasedInfimum hPF hp hMoment hμ I hint _ _ _

/-- **Every phased slot link has an integrable normalized negative part.** -/
theorem integrable_negative_phasedX (I : Run P p S)
    (hint : ∀ l : I.Λ, Integrable (Closure.Improvement.phasedGauge hPF hp hMoment hμ I l) (I.Q F))
    (a : Fin (I.plan.links : ℕ)) (i : ℤ) :
    Integrable (fun ω => max (-(Closure.Improvement.phasedX hPF hp hMoment hμ I a i ω / I.β)) 0)
      (I.Q F) := by
  apply ((integrable_negative_phasedX_raw hPF hp hMoment hμ I hint a i).div_const I.β).congr
  filter_upwards [] with ω
  simp only [← max_div_div_right I.β_pos.le, zero_div, neg_div]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts
