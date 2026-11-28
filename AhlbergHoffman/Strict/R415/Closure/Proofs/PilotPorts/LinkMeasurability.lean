/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.GaugeBasics
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Family
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Attainment
import Mathlib.Tactic

/-! # Measurability of the phased link fields

These are the measurability of the link field `X` and of the recipe rows, for the phased link
fields. The phased cost
of a crossing is `Links.cost` plus a term that does not depend on the crossing (the two center
gauges change from the old gauge to the phased one), so the phased infimum is the infimum over
the countable crossing codes of the old code values plus one measurable function.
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

theorem measurable_phasedInterpolatedGauge (I : Run P p S) (w : WorldKey) (j : ℤ)
    {u : I.Ω → ℝ} (hu : Measurable u) :
    Measurable (fun ω =>
      Closure.Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I w j ω (u ω)) :=
  Recipes.Primary.measurable_interpolatedGauge I.f.h (World.measurable_environment _ _)
    (Recipes.Integrator.measurable_road I w _)
    (fun _ => measurable_phasedGauge hPF hp hMoment hμ I _) hu

theorem measurable_linksInterpolatedGauge (I : Run P p S) (w : WorldKey) (j : ℤ)
    {u : I.Ω → ℝ} (hu : Measurable u) :
    Measurable (fun ω => Links.interpolatedGauge hPF hp hMoment hμ I w j ω (u ω)) :=
  Recipes.Primary.measurable_interpolatedGauge I.f.h (World.measurable_environment _ _)
    (Recipes.Integrator.measurable_road I w _)
    (fun _ => Recipes.Integrator.measurable_gauge hPF hp hMoment hμ I _) hu

/-- The phased crossing cost is `Links.cost` plus a term independent of the crossing. -/
theorem phasedCost_eq (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c : Links.Crossing I w j row ω) :
    Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c =
      Links.cost hPF hp hMoment hμ I w j row ω c +
        ((Closure.Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I w j ω
              (Links.center I w j row ω) -
            Links.interpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω)) -
          (Closure.Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I w (j + 1) ω
              (Links.center I w (j + 1) row ω) -
            Links.interpolatedGauge hPF hp hMoment hμ I w (j + 1) ω
              (Links.center I w (j + 1) row ω))) := by
  unfold Closure.Improvement.phasedCost Links.cost
  ring

/-- The real phased infimum is measurable, through the countable crossing codes. -/
theorem measurable_toReal_phasedInfimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    Measurable (fun ω =>
      (Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω).toReal) := by
  set D : I.Ω → ℝ := fun ω =>
    (Closure.Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I w j ω
          (Links.center I w j row ω) -
        Links.interpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω)) -
      (Closure.Improvement.phasedInterpolatedGauge hPF hp hMoment hμ I w (j + 1) ω
          (Links.center I w (j + 1) row ω) -
        Links.interpolatedGauge hPF hp hMoment hμ I w (j + 1) ω
          (Links.center I w (j + 1) row ω)) with hDdef
  have hc (k : ℤ) := Recipes.Integrator.LinkCoding.measurable_center I w k row
  have hD : Measurable D :=
    ((measurable_phasedInterpolatedGauge hPF hp hMoment hμ I w j (hc j)).sub
      (measurable_linksInterpolatedGauge hPF hp hMoment hμ I w j (hc j))).sub
    ((measurable_phasedInterpolatedGauge hPF hp hMoment hμ I w (j + 1) (hc (j + 1))).sub
      (measurable_linksInterpolatedGauge hPF hp hMoment hμ I w (j + 1) (hc (j + 1))))
  have heq : ∀ ω, Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω =
      ⨅ q : Recipes.Integrator.LinkCoding.Code,
        if Recipes.Integrator.LinkCoding.eligible I w j row ω q then
          ((Recipes.Integrator.LinkCoding.value hPF hp hMoment hμ I w j row q ω + D ω : ℝ) :
            EReal)
        else ⊤ := by
    intro ω
    apply le_antisymm
    · apply le_iInf
      intro q
      split_ifs with hq
      · refine (iInf_le (fun c => (Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c :
          EReal)) (Recipes.Integrator.LinkCoding.realizeCode hPF hp hMoment hμ I w j row ω
            ⟨q, hq⟩)).trans_eq ?_
        rw [phasedCost_eq, ← Recipes.Integrator.LinkCoding.value_eq_cost_realizeCode]
      · exact le_top
    · apply le_iInf
      intro c
      obtain ⟨q, hq⟩ := Recipes.Integrator.LinkCoding.cover hPF hp hMoment hμ I w j row ω c
      refine (iInf_le _ q.val).trans ?_
      rw [ite_eq_left q.property, phasedCost_eq]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hm : Measurable (fun ω => ⨅ q : Recipes.Integrator.LinkCoding.Code,
      if Recipes.Integrator.LinkCoding.eligible I w j row ω q then
        ((Recipes.Integrator.LinkCoding.value hPF hp hMoment hμ I w j row q ω + D ω : ℝ) : EReal)
      else ⊤) :=
    Measurable.iInf fun q => Measurable.ite
      (Recipes.Integrator.LinkCoding.measurableSet_eligible I w j row q)
      (measurable_coe_real_ereal.comp
        ((Recipes.Integrator.LinkCoding.measurable_value hPF hp hMoment hμ I w j row q).add hD))
      measurable_const
  have hfun : (fun ω => (Closure.Improvement.phasedInfimum hPF hp hMoment hμ I w j row ω).toReal) =
      fun ω => (⨅ q : Recipes.Integrator.LinkCoding.Code,
        if Recipes.Integrator.LinkCoding.eligible I w j row ω q then
          ((Recipes.Integrator.LinkCoding.value hPF hp hMoment hμ I w j row q ω + D ω : ℝ) :
            EReal)
        else ⊤).toReal := by
    funext ω
    rw [heq ω]
  rw [hfun]
  exact measurable_ereal_toReal.comp hm

/-- **The phased slot link is measurable.** -/
theorem measurable_phasedX (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (i : ℤ) :
    Measurable (Closure.Improvement.phasedX hPF hp hMoment hμ I a i) :=
  measurable_toReal_phasedInfimum hPF hp hMoment hμ I _ i _

/-- **The phased link rows are measurable.** -/
theorem measurable_phasedRecipeRows (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (j : ℕ)
    (k : ℤ) : Measurable (Closure.Improvement.phasedRecipeRows hPF hp hMoment hμ I a j k) :=
  (measurable_toReal_phasedInfimum hPF hp hMoment hμ I _ j _).div_const _

/-- **A nonempty crossing class has a crossing of minimal phased cost**: the phased cost
is `Links.cost` plus a term independent of the crossing, so the old minimizer works. -/
theorem phased_exists_minimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (hne : Nonempty (Links.Crossing I w j row ω)) :
    ∃ c : Links.Crossing I w j row ω, ∀ c',
      Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c ≤
        Closure.Improvement.phasedCost hPF hp hMoment hμ I w j row ω c' := by
  obtain ⟨c, -, hmin⟩ :=
    Recipes.Integrator.LinkCoding.exists_minimum hPF hp hMoment hμ I w j row ω hne
  refine ⟨c, fun d => ?_⟩
  rw [phasedCost_eq, phasedCost_eq]
  linarith [hmin d]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts
