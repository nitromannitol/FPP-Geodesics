/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.R413.Travel.ShapeProb

/-!
# The shape theorem in probability: the origin and the translation

Auxiliary lemmas for `eventually_measure_exists_abs_passageTime_sub_gt_le`. The event `originBad μ D η s` says that
some site `z` with `|z| ≤ D s` has `|T(0, z) - μ(z)| > η s`. Its probability tends to zero
(`eventually_measure_originBad_le`): beyond a radius `R` the almost sure shape theorem controls it
(`R413.tendsto_measure_shapeBad`), and the finitely many sites of norm below `R` have finite passage times
(`tendsto_measure_abs_sub_gt`). The event at a root `A` is the preimage of the one at the origin under the translation
by `A` (`rootBad_eq_preimage`), so it has the same probability.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.ShapeInProbabilityAux

/-- Some site `z` of norm at most `D s` has `|T(0, z) - μ(z)| > η s`. -/
def originBad (μ : PlaneNorm) (D η s : ℝ) : Set Config :=
  {ω | ∃ z : ℤ × ℤ, ‖toPlane z‖ ≤ D * s ∧ η * s < |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)|}

/-- Some site `w` with `|w - A| ≤ D s` has `|T(A, w) - μ(w - A)| > η s`. -/
def rootBad (μ : PlaneNorm) (D η s : ℝ) (A : ℤ × ℤ) : Set Config :=
  {ω | ∃ w : ℤ × ℤ, ‖toPlane (w - A)‖ ≤ D * s ∧ η * s < |(passageTime ω A w : ℝ) - μ.1 (toPlane (w - A))|}

/-- The event at the root `A` is the preimage of the event at the origin under the translation by `A`. -/
theorem rootBad_eq_preimage (μ : PlaneNorm) (D η s : ℝ) (A : ℤ × ℤ) :
    rootBad μ D η s A = Shape.shift A ⁻¹' originBad μ D η s := by
  ext ω
  simp only [rootBad, originBad, mem_preimage, Set.mem_ofPred_eq, Shape.passageTime_shift, zero_add]
  constructor
  · rintro ⟨w, h1, h2⟩
    exact ⟨w - A, h1, by simpa using h2⟩
  · rintro ⟨z, h1, h2⟩
    exact ⟨z + A, by simpa using h1, by simpa using h2⟩

/-- The event at the origin is measurable. -/
theorem measurableSet_originBad (μ : PlaneNorm) (D η s : ℝ) : MeasurableSet (originBad μ D η s) := by
  have : originBad μ D η s = ⋃ z : ℤ × ℤ, ⋃ (_ : ‖toPlane z‖ ≤ D * s),
      {ω | η * s < |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)|} := by
    ext ω; simp [originBad]
  rw [this]
  refine MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((Shape.measurable_passageTime_real 0 z).sub measurable_const))

/-- The event at a root `A` has the probability of the event at the origin. -/
theorem measure_rootBad {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    (μ : PlaneNorm) (D η s : ℝ) (A : ℤ × ℤ) : P (rootBad μ D η s A) = P (originBad μ D η s) := by
  rw [rootBad_eq_preimage]
  exact (Shape.measurePreserving_shift hP A).measure_preimage_equiv _

/-- At a fixed site, `P(|T(0, z) - μ(z)| > η s) → 0` as `s → ∞`. -/
theorem tendsto_measure_abs_sub_gt {P : Measure Config} [IsProbabilityMeasure P] (μ : PlaneNorm) {η : ℝ}
    (hη : 0 < η) (z : ℤ × ℤ) :
    Tendsto (fun s : ℝ => P {ω | η * s < |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)|}) atTop (𝓝 0) := by
  have hbound : ∀ᶠ s : ℝ in atTop, P {ω | η * s < |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)|} ≤
      P {ω | η * s < (passageTime ω 0 z : ℝ)} := by
    filter_upwards [eventually_ge_atTop (μ.1 (toPlane z) / η)] with s hs
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hm : 0 ≤ μ.1 (toPlane z) := apply_nonneg μ.1 _
    have hms : μ.1 (toPlane z) ≤ η * s := by rwa [div_le_iff₀ hη, mul_comm] at hs
    have hT : (0 : ℝ) ≤ (passageTime ω 0 z : ℝ) := NNReal.coe_nonneg _
    rcases lt_abs.1 hω with h | h <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((R413.tendsto_measure_lt_passageTime (P := P) z).comp (tendsto_id.const_mul_atTop hη))
    (Eventually.of_forall fun _ => zero_le) hbound

/-- The finitely many sites of norm at most `R` contribute probability tending to zero. -/
theorem tendsto_measure_small {P : Measure Config} [IsProbabilityMeasure P] (μ : PlaneNorm) {η : ℝ} (hη : 0 < η)
    (R : ℝ) :
    Tendsto (fun s : ℝ => P {ω | ∃ z ∈ R413.ballPts R, η * s < |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)|})
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun s : ℝ => ∑ z ∈ R413.ballPts R,
      P {ω | η * s < |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)|}) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := R413.ballPts R) (M := ℝ≥0∞)]
    exact tendsto_finsetSum _ fun z _ => tendsto_measure_abs_sub_gt μ hη z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun s => ?_
  have : {ω : Config | ∃ z ∈ R413.ballPts R, η * s < |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)|} =
      ⋃ z ∈ R413.ballPts R, {ω | η * s < |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)|} := by
    ext ω; simp
  rw [this]
  exact measure_biUnion_finset_le _ _

/-- **The shape theorem in probability at the origin.** `P(originBad μ D η s) ≤ δ` for all large `s`. -/
theorem eventually_measure_originBad_le {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) {D η : ℝ} (hD : 0 < D) (hη : 0 < η) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ s₀ : ℝ, ∀ s : ℝ, s₀ ≤ s → P (originBad μ D η s) ≤ δ := by
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  have hδ' : 0 < η / D := div_pos hη hD
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((R413.tendsto_measure_shapeBad hμ hδ').eventually (Iic_mem_nhds hδ2))
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((tendsto_measure_small (P := P) μ hη R).eventually (Iic_mem_nhds hδ2))
  refine ⟨s₀, fun s hs => ?_⟩
  have hsub : originBad μ D η s ⊆ R413.shapeBad μ (η / D) R ∪
      {ω | ∃ z ∈ R413.ballPts R, η * s < |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)|} := by
    rintro ω ⟨z, hzD, hz⟩
    by_cases hzR : R ≤ ‖toPlane z‖
    · refine Or.inl ⟨z, hzR, lt_of_le_of_lt ?_ hz⟩
      calc η / D * ‖toPlane z‖ ≤ η / D * (D * s) := by gcongr
        _ = η * s := by field_simp
    · exact Or.inr ⟨z, R413.mem_ballPts (not_le.1 hzR).le, hz⟩
  calc P (originBad μ D η s) ≤ P (R413.shapeBad μ (η / D) R ∪
        {ω | ∃ z ∈ R413.ballPts R, η * s < |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)|}) := measure_mono hsub
    _ ≤ P (R413.shapeBad μ (η / D) R) + P {ω | ∃ z ∈ R413.ballPts R,
        η * s < |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)|} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add (hR R le_rfl) (hs₀ s hs)
    _ = δ := ENNReal.add_halves δ

end AhlbergHoffman.Ordinary.ShapeInProbabilityAux
