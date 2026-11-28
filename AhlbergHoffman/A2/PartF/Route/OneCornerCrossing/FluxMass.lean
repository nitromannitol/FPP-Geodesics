/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.FluxCell
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Edge masses of the level current

The mass at a reference edge is the expected positive part of its level drop.
Summing the constant outward steps gives the current's mean displacement.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

noncomputable def edgeCrossMeasure (A : Config → Vertex → ℝ) (P : Measure Config) (i : Fin 4) :
    Measure State := ((P.prod volume).restrict {p : Config × ℝ | IsCrossing A (referenceState i p)}).map
      (referenceState i)

theorem edgeCrossMeasure_mass {P : Measure Config} [SFinite P] {A : Config → Vertex → ℝ}
    (hA : ∀ x, AEMeasurable (fun ω => A ω x) P) (i : Fin 4) :
    edgeCrossMeasure A P i univ =
      ∫⁻ ω, ENNReal.ofReal (A ω (corner 0 i) - A ω (corner 0 (i + 1))) ∂P := by
  rw [edgeCrossMeasure, Measure.map_apply (measurable_referenceState i) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ,
    Measure.prod_apply₀ (nullMeasurableSet_reference_crossing hA i)]
  apply lintegral_congr
  intro ω
  have he : Prod.mk ω ⁻¹' {p : Config × ℝ | IsCrossing A (referenceState i p)} =
      Ioo (A ω (corner 0 (i + 1))) (A ω (corner 0 i)) \ range (A ω) := by
    ext s
    simp only [mem_preimage, Set.mem_ofPred_eq, IsCrossing, referenceState, IsOutgoing,
      Set.mem_sdiff, mem_Ioo]
    tauto
  rw [he, measure_sdiff_null ((countable_range (A ω)).measure_zero volume), Real.volume_Ioo]

theorem edgeCrossMeasure_real_mass {P : Measure Config} [SFinite P] {A : Config → Vertex → ℝ}
    (hA : ∀ x, AEMeasurable (fun ω => A ω x) P) (i : Fin 4)
    (hi : Integrable (fun ω => max (A ω (corner 0 i) - A ω (corner 0 (i + 1))) 0) P) :
    (edgeCrossMeasure A P i univ).toReal =
      ∫ ω, max (A ω (corner 0 i) - A ω (corner 0 (i + 1))) 0 ∂P := by
  rw [edgeCrossMeasure_mass hA]
  have he : (fun ω => ENNReal.ofReal (A ω (corner 0 i) - A ω (corner 0 (i + 1)))) =
      (fun ω => ENNReal.ofReal (max (A ω (corner 0 i) - A ω (corner 0 (i + 1))) 0)) := by
    funext ω
    simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (zero_le : (0 : ℝ≥0∞) ≤ _)]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => le_max_right _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun ω => le_max_right (A ω (corner 0 i) - A ω (corner 0 (i + 1))) 0)]

theorem integral_outwardStep_eq_sum {P : Measure Config} {A : Config → Vertex → ℝ}
    [IsFiniteMeasure (crossMeasure A P)] :
    ∫ ξ, outwardStep ξ ∂crossMeasure A P =
      ∑ i : Fin 4, (edgeCrossMeasure A P i univ).toReal • toPlane (step i) := by
  have hsum : crossMeasure A P = ∑ i : Fin 4, edgeCrossMeasure A P i := rfl
  have hle (i : Fin 4) : edgeCrossMeasure A P i ≤ crossMeasure A P := by
    rw [hsum]
    exact Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ i)
  have hi (i : Fin 4) : IsFiniteMeasure (edgeCrossMeasure A P i) :=
    isFiniteMeasure_of_le (crossMeasure A P) (hle i)
  have hint (i : Fin 4) : Integrable outwardStep (edgeCrossMeasure A P i) := by
    let inst := hi i
    exact integrable_edge_function (fun j => toPlane (step j))
  rw [hsum, integral_finsetSum_measure (fun i _ => hint i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [edgeCrossMeasure, integral_map (measurable_referenceState i).aemeasurable
    measurable_outwardStep.aestronglyMeasurable]
  change (∫ p : Config × ℝ, toPlane (step i) ∂((P.prod volume).restrict
    {p : Config × ℝ | IsCrossing A (referenceState i p)})) = _
  rw [integral_const]
  congr 1
  simp only [Measure.real, Measure.map_apply
    (measurable_referenceState i) MeasurableSet.univ, preimage_univ]

end OneCornerCrossingAux
end AhlbergHoffman.A2.PartF
