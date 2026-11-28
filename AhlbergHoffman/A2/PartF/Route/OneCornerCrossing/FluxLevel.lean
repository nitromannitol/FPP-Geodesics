/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.FluxMass
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.CrossingInverse
public import AhlbergHoffman.A2.PartB.CornerFlux.Assembly.Means
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction.Arcs

/-!
# Flux of a stationary level cocycle

Invariance removes midpoint offsets and pairs the
predecessor step with the outward step. Edge masses are positive parts of
increments; stationarity pairs opposite edges, leaving the mean increments.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

theorem integrable_canon_coordinate (hF101 : Stmt.F101) (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) {C : Canon} (hC : IsCanon P C)
    {r : Slope} (hr : r ∈ slopeSet P) (x y : Vertex) :
    Integrable (fun ω => C.B r ω x y) P := by
  refine (integrable_passageTime_of_moment' hP.moment x y).mono'
    (aemeasurable_canon_coordinate hC hr x y).aestronglyMeasurable ?_
  filter_upwards [hF101 P hP hC hr] with ω h
  rw [Real.norm_eq_abs]
  exact h.2.1 x y

theorem integral_shift_eq {P : Measure Config} {f : Config → ℝ} (hf : Integrable f P)
    {z : Vertex} (hmp : MeasurePreserving (latticeShift z) P P) :
    ∫ ω, f (latticeShift z ω) ∂P = ∫ ω, f ω ∂P := by
  have h := integral_map hmp.measurable.aemeasurable
    (show AEStronglyMeasurable f (P.map (latticeShift z)) from by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h.symm

theorem integral_max_sub_max_neg {P : Measure Config} [IsFiniteMeasure P] {f : Config → ℝ} (hf : Integrable f P) :
    (∫ ω, max (f ω) 0 ∂P) - (∫ ω, max (-f ω) 0 ∂P) = ∫ ω, f ω ∂P := by
  have hp : Integrable (fun ω => max (f ω) 0) P := hf.sup (integrable_const 0)
  have hn : Integrable (fun ω => max (-f ω) 0) P := hf.neg.sup (integrable_const 0)
  rw [← integral_sub hp hn]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    dsimp only
    rcases le_total 0 (f ω) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- The mean outward step is the quarter turn of the two mean increments. -/
theorem integral_outwardStep_stationary {P : Measure Config} [IsProbabilityMeasure P]
    {A : Config → Vertex → ℝ} [IsFiniteMeasure (crossMeasure A P)]
    (hA : ∀ x, Integrable (fun ω => A ω x) P)
    (hmp : ∀ z, MeasurePreserving (latticeShift z) P P)
    (hc : ∀ᵐ ω ∂P, A ω 0 = 0 ∧ ∀ z x : Vertex,
      A (latticeShift z ω) x = A ω (x + z) - A ω z) :
    ∫ ξ, outwardStep ξ ∂crossMeasure A P =
      !₂[-(∫ ω, A ω (0, 1) ∂P), ∫ ω, A ω (1, 0) ∂P] := by
  have hm (i : Fin 4) := edgeCrossMeasure_real_mass (fun x => (hA x).aemeasurable) i
    (((hA (corner 0 i)).sub (hA (corner 0 (i + 1)))).sup (integrable_const 0))
  have he₀ : (fun ω => A ω (corner 0 0) - A ω (corner 0 (0 + 1))) =ᵐ[P]
      (fun ω => -A ω (1, 0)) := by
    filter_upwards [hc] with ω h
    change A ω 0 - A ω (1, 0) = _
    rw [h.1, zero_sub]
  have he₃ : (fun ω => A ω (corner 0 3) - A ω (corner 0 (3 + 1))) =ᵐ[P]
      (fun ω => A ω (0, 1)) := by
    filter_upwards [hc] with ω h
    change A ω (0, 1) - A ω 0 = _
    rw [h.1, sub_zero]
  have he₂ : (fun ω => A ω (corner 0 2) - A ω (corner 0 (2 + 1))) =ᵐ[P]
      (fun ω => A (latticeShift (0, 1) ω) (1, 0)) := by
    filter_upwards [hc] with ω h
    have he := h.2 (0, 1) (1, 0)
    simpa [corner] using he.symm
  have he₁ : (fun ω => A ω (corner 0 1) - A ω (corner 0 (1 + 1))) =ᵐ[P]
      (fun ω => -A (latticeShift (1, 0) ω) (0, 1)) := by
    filter_upwards [hc] with ω h
    have he := h.2 (1, 0) (0, 1)
    have ht : (0, 1) + (1, 0) = ((1, 1) : Vertex) := rfl
    rw [ht] at he
    change A ω (1, 0) - A ω (1, 1) = _
    linarith only [he]
  have hm₀ : (edgeCrossMeasure A P 0 univ).toReal = ∫ ω, max (-A ω (1, 0)) 0 ∂P :=
    (hm 0).trans (integral_congr_ae (he₀.fun_comp (fun x => max x 0)))
  have hm₃ : (edgeCrossMeasure A P 3 univ).toReal = ∫ ω, max (A ω (0, 1)) 0 ∂P :=
    (hm 3).trans (integral_congr_ae (he₃.fun_comp (fun x => max x 0)))
  have hm₂ : (edgeCrossMeasure A P 2 univ).toReal = ∫ ω, max (A ω (1, 0)) 0 ∂P := by
    apply (hm 2).trans
    apply (integral_congr_ae (he₂.fun_comp (fun x => max x 0))).trans
    exact integral_shift_eq ((hA (1, 0)).sup (integrable_const 0)) (hmp (0, 1))
  have hm₁ : (edgeCrossMeasure A P 1 univ).toReal = ∫ ω, max (-A ω (0, 1)) 0 ∂P := by
    apply (hm 1).trans
    apply (integral_congr_ae (he₁.fun_comp (fun x => max x 0))).trans
    exact integral_shift_eq ((hA (0, 1)).neg.sup (integrable_const 0)) (hmp (1, 0))
  have hx := integral_max_sub_max_neg (hA (1, 0))
  have hy := integral_max_sub_max_neg (hA (0, 1))
  rw [integral_outwardStep_eq_sum, Fin.sum_univ_four, hm₀, hm₁, hm₂, hm₃,
    toPlane_step_zero, toPlane_step_one, toPlane_step_two, toPlane_step_three]
  ext j
  fin_cases j <;> simp <;> linarith only [hx, hy]

end OneCornerCrossingAux

theorem Route.F109 (hF101 : Stmt.F101) (hF105 : Stmt.F105) (hF107 : Stmt.F107) : Stmt.F109 := by
  intro P _ hP C hC r₁ r₂ hr₁ hr₂
  let A := level C r₁ r₂
  let inst := (hF105 P hP hC hr₁ hr₂).1
  have hA (x : Vertex) : Integrable (fun ω => A ω x) P :=
    (OneCornerCrossingAux.integrable_canon_coordinate hF101 P hP hC hr₂ 0 x).sub
      (OneCornerCrossingAux.integrable_canon_coordinate hF101 P hP hC hr₁ 0 x)
  obtain ⟨hi, he⟩ := OneCornerCrossingAux.integral_midDisp_eq_neg_step
    (fun x => (hA x).aemeasurable) (hF107 P hP hC hr₁ hr₂).1.1 (hF107 P hP hC hr₁ hr₂).1.2
  refine ⟨hi, fun w => ?_⟩
  rw [he, OneCornerCrossingAux.integral_outwardStep_stationary hA hP.ergodic.1
    (OneCornerCrossingAux.ae_level_covariance hF101 P hP hC hr₁ hr₂)]
  rw [integral_add ((hA (1, 0)).mul_const _) ((hA (0, 1)).mul_const _),
    integral_mul_const, integral_mul_const]
  simp only [inner_neg_left, inner_plane, planeRot, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end AhlbergHoffman.A2.PartF
