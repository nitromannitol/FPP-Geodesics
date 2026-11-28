/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.TripError
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Side

/-! # Local comparisons at every fixed pair of label phases

The local
extension is made before integration and never observes the tracking event.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem exists_fixedPhaseComparison (I : Run P p S) (hside : Side I)
    (l l' : I.Λ) (hw : labelWorld l = labelWorld l')
    (a : Fin (I.plan.phaseSize : ℕ))
    (hz : |(Gauges.registration I a l).1 - (Gauges.registration I a l').1| +
      |(Gauges.registration I a l).2 - (Gauges.registration I a l').2| ≤ 1)
    (b b' : Fin (I.plan.phaseSize : ℕ)) :
    ∃ e : I.Ω → ℝ,
      Measurable[World.observation (localSpatial I (labelWorld l) a I.plan.H (Gauges.registration I a l))] e ∧
      ∀ᵐ ω ∂I.Q F, |e ω -
        (phasePotential hPF hp hMoment hμ I l' b' ω - phasePotential hPF hp hMoment hμ I l b ω)| ≤
          comparisonEnvelope hPF hp hMoment hμ I l l' b b' ω := by
  let J := localSpatial I (labelWorld l) a I.plan.H (Gauges.registration I a l)
  let T := comparisonTracking I l l' b b'
  have hT := ae_comparisonTracking hPF I hside.divisible l l' hw a hz b b'
  have hR := ae_label_control hPF hp hMoment hμ I l b
  have hS := ae_label_control hPF hp hMoment hμ I l' b'
  by_cases ho : Gauges.copyOrientation I l.2.1 = Gauges.copyOrientation I l'.2.1
  · obtain ⟨e,hem,heq⟩ := exists_local_extension I J T
      (joinedComparison I l l' a b b' I.plan.H ho)
      (measurable_joinedComparison I hside.divisible l l' hw a hz b b' I.plan.H hside.plan.radius hside.scale ho)
    refine ⟨e,hem,?_⟩
    filter_upwards [hT,hR,hS,ae_aux_control hPF hp hMoment hμ I l] with ω ht hr hs hu
    have he := congrArg (fun w => Gauges.environment I w ω) hw.symm
    rw [he] at hs
    rw [heq ⟨ω,ht⟩]
    exact joinedComparison_error hPF hp hMoment hμ I l l' hw a b b' I.plan.H
      hside.plan.radius hside.scale ho ⟨ω,ht⟩ _ _ _ hr hs hu
  · obtain ⟨e,hem,heq⟩ := exists_local_extension I J T
      (directComparison I l l' a b b' I.plan.H ho)
      (measurable_directComparison I hside.divisible l l' hw a hz b b' I.plan.H hside.plan.radius hside.scale ho)
    refine ⟨e,hem,?_⟩
    filter_upwards [hT,hR,hS,ae_auxEnvelope_nonneg hPF hp hMoment hμ I l] with ω ht hr hs hu
    have he := congrArg (fun w => Gauges.environment I w ω) hw.symm
    rw [he] at hs
    rw [heq ⟨ω,ht⟩]
    exact (directComparison_error hPF hp hMoment hμ I l l' hw a b b' I.plan.H
      hside.plan.radius hside.scale ho ⟨ω,ht⟩ _ _ hr hs).trans (le_add_of_nonneg_right hu)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
