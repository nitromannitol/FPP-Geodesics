/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.TwoRoutesProperties
public import AhlbergHoffman.Strict.Roads.CostReindex

/-! # Translated copies on the original complete product space

Each translated rule has the
required marginal law by the proved input-shift invariance. Independence
between different road copies is unnecessary for the sums of expectations;
the lowering coins and samples remain independent of the complete input.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Strict.Roads

open R415.P1

variable {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
variable {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}

def translatedRule (R : AdmissibleRoad P n frame d r U) (z : ℤ × ℤ)
    (q : Config × (U.Index → U.Sample)) : ParametrizedWalk :=
  translateRoad (R.rule (inputShift U z q)) z

theorem measurable_translatedRule {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (R : AdmissibleRoad P n frame d r U) (z : ℤ × ℤ) :
    letI := U.sampleMeasurable
    Measurable (translatedRule R z) := by
  let := U.sampleMeasurable
  have hR : Measurable R.rule := (measurable_road_rule_iff _).mpr R.measurable_rule
  exact measurable_translateRoad.comp
    ((hR.comp (measurePreserving_inputShift hPF U z).measurable).prodMk measurable_const)

theorem ae_translatedRule_tracking {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (R : AdmissibleRoad P n frame d r U) (z : ℤ × ℤ) :
    letI := U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)), ∀ u : ℝ,
      ‖frame ((1/(n : ℝ)) • walkPoint (translatedRule R z q) u -
        ((1/(n : ℝ)) • toPlane z + (translatedRule R z q).1.2 u • d))‖ ≤ r := by
  let := U.sampleMeasurable
  filter_upwards [(measurePreserving_inputShift hPF U z).quasiMeasurePreserving.ae R.tracking]
    with q hq
  intro u
  have hp := walkPoint_translate (R.rule (inputShift U z q)) z u
  change walkPoint (translatedRule R z q) u = _ at hp
  rw [hp, smul_add]
  change ‖frame ((1/(n : ℝ)) • walkPoint (R.rule (inputShift U z q)) u +
    (1/(n : ℝ)) • toPlane z - ((1/(n : ℝ)) • toPlane z +
      (R.rule (inputShift U z q)).1.2 u • d))‖ ≤ r
  convert hq u using 1
  congr 1
  abel_nf

theorem translatedRule_record_eq_of_inputs_eq
    (R : AdmissibleRoad P n frame d r U) (z : ℤ × ℤ) {a b : ℝ} (hab : a ≤ b)
    (ω ω' : Config) (u : U.Index → U.Sample)
    (hω : ∀ e ∈ nominalTubeEdges n frame d a b, ω (Bridge.edgeShift z e) = ω' (Bridge.edgeShift z e)) :
    roadRecord (translatedRule R z (ω, u)) a b hab =
      roadRecord (translatedRule R z (ω', u)) a b hab := by
  have hraw : roadRecord (R.rule (inputShift U z (ω, u))) a b hab =
      roadRecord (R.rule (inputShift U z (ω', u))) a b hab := by
    apply roadRecord_eq_of_tube_inputs_eq R hab (Shape.shift z ω) (Shape.shift z ω')
      (privateShift U z u) (privateShift U z u)
    · simpa only [Shape.shift_apply, Function.comp_apply] using hω
    · intro i _
      rfl
  unfold translatedRule
  rw [roadRecord_translate, roadRecord_translate, hraw]

end AhlbergHoffman.Strict.Roads
