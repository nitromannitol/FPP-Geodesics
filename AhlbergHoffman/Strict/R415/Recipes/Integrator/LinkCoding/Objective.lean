/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Physical
import AhlbergHoffman.Strict.R415.Recipes.Primary.Measurable
import AhlbergHoffman.Strict.R415.Recipes.Integrator.Measurability

/-! # Continuous physical costs with measurable world inputs

Only endpoint
fractions are optimized here. All randomness has domain `I.Ω`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

theorem steps_cost_eq (q : Code) (t : Fractions q) (env : Config) :
    ((((steps q t).map (fun s => s.cost env)).sum : ℝ≥0) : ℝ) =
      ∑ i : Fin q.2.2.1, |((t.2.2 i).2 : ℝ) - ((t.2.2 i).1 : ℝ)| *
        (env ⟨s((q.2.2.2 i).val.1, (q.2.2.2 i).val.2), (q.2.2.2 i).property⟩ : ℝ) := by
  simp only [steps, List.map_ofFn, List.sum_ofFn, NNReal.coe_sum, Function.comp_apply,
    StepDescription.cost, StepDescription.step, metricGraphStepCost, NNReal.coe_mul,
    coe_nnnorm, Real.norm_eq_abs]

theorem continuous_signedOccurrencePrimitive (h : Plane →L[ℝ] ℝ) (env : Config) (R : ParametrizedWalk) :
    Continuous (P2.signedOccurrencePrimitive h env R) := by
  have he := funext (P2.signedOccurrencePrimitive_eq_interpolateSequence h env R)
  rw [he]
  exact Roads.continuous_interpolateSequence _

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

open AhlbergHoffman.Strict.R415.Integrator

theorem continuous_objective (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (q : Code) (ω : I.Ω) :
    Continuous (objective hPF hp hMoment hμ I w j row q ω) := by
  have hl : Continuous (leftOccurrence q) := by unfold leftOccurrence; fun_prop
  have hr : Continuous (rightOccurrence q) := by unfold rightOccurrence; fun_prop
  have hsum : Continuous (fun t : Fractions q =>
      ((((steps q t).map (fun s => s.cost (Gauges.environment I w ω))).sum : ℝ≥0) : ℝ)) := by
    simp_rw [steps_cost_eq]
    apply continuous_finsetSum
    intro i _
    fun_prop
  have hcL := continuous_signedOccurrencePrimitive I.f.h (Gauges.environment I w ω) (Links.wall I w j ω)
  have hcR := continuous_signedOccurrencePrimitive I.f.h (Gauges.environment I w ω) (Links.wall I w (j + 1) ω)
  have hlin := I.f.h.continuous.comp
    (((continuous_walkPoint (Links.wall I w (j + 1) ω)).comp hr).sub
      ((continuous_walkPoint (Links.wall I w j ω)).comp hl))
  unfold objective P2.rawOccurrenceCost
  exact (((((hcL.comp hl).sub continuous_const).add (hsum.sub hlin)).add
    (continuous_const.sub (hcR.comp hr))).add continuous_const).sub continuous_const

theorem measurable_centerGauge (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    Measurable (fun ω => Links.interpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω)) :=
  Primary.measurable_interpolatedGauge I.f.h (World.measurable_environment _ _)
    (measurable_road I w (Gauges.wallCopy I w j))
    (fun k => measurable_gauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, k, 0))
    (measurable_center I w j row)

theorem measurable_objective (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (q : Code) (t : Fractions q) :
    Measurable (fun ω => objective hPF hp hMoment hμ I w j row q ω t) := by
  have he : Measurable (Gauges.environment I w) := World.measurable_environment _ _
  have hL := measurable_road I w (Gauges.wallCopy I w j)
  have hR := measurable_road I w (Gauges.wallCopy I w (j + 1))
  have hl : Measurable (fun _ : I.Ω => leftOccurrence q t) := measurable_const
  have hr : Measurable (fun _ : I.Ω => rightOccurrence q t) := measurable_const
  have hsum : Measurable (fun ω : I.Ω =>
      ((((steps q t).map (fun s => s.cost (Gauges.environment I w ω))).sum : ℝ≥0) : ℝ)) := by
    simp_rw [steps_cost_eq]
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.mul (measurable_coe_nnreal_real.comp
      ((measurable_pi_apply _).comp he))
  have hlin := (Primary.measurable_form_walkPoint I.f.h hR hr).sub
    (Primary.measurable_form_walkPoint I.f.h hL hl)
  have hlin' : Measurable (fun ω : I.Ω => I.f.h
      (walkPoint (Links.wall I w (j + 1) ω) (rightOccurrence q t) -
        walkPoint (Links.wall I w j ω) (leftOccurrence q t))) := by
    simp only [map_sub]
    exact hlin
  exact (((((Primary.measurable_rawOccurrenceCost I.f.h he hL
    (measurable_center I w j row) hl).add (hsum.sub hlin')).add
      (Primary.measurable_rawOccurrenceCost I.f.h he hR hr (measurable_center I w (j + 1) row))).add
        (measurable_centerGauge hPF hp hMoment hμ I w j row)).sub
          (measurable_centerGauge hPF hp hMoment hμ I w (j + 1) row))

/-- Continuous objective for one compact route problem. -/
def costMap (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (q : Code) (ω : I.Ω) : C(Fractions q, ℝ) :=
  ⟨objective hPF hp hMoment hμ I w j row q ω, continuous_objective hPF hp hMoment hμ I w j row q ω⟩

theorem measurable_codeMinimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (q : Code) :
    Measurable (fun ω => constrainedMinimum (constraint I w j row q ω)
      (costMap hPF hp hMoment hμ I w j row q ω)) :=
  measurable_constrainedMinimum_family _ _ (measurable_constraint I w j row q)
    (measurable_objective hPF hp hMoment hμ I w j row q)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
