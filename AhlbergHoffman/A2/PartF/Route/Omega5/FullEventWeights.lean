/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Omega5
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Coefficients
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Speed
public import AhlbergHoffman.A2.Shape.MomentsAux
public import AhlbergHoffman.A2.Shape.ShiftZpow

/-!
# The summable edge-weight event

Tonelli and the stationary edge means give almost-sure
summability. The extended nonnegative sum gives measurability. Reindexing
and the two-sided coefficient comparison give exact translation invariance.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace Omega5Aux

/-- The weight of the positively oriented edge indexed by `e`. -/
def positiveEdgeWeight (ω : Config) (e : EdgeIndex) : ℝ :=
  if e.2 = 0 then (ω (hEdge e.1) : ℝ) else (ω (vEdge e.1) : ℝ)

theorem positiveEdgeWeight_nonneg (ω : Config) (e : EdgeIndex) :
    0 ≤ positiveEdgeWeight ω e := by
  unfold positiveEdgeWeight
  split_ifs <;> exact NNReal.coe_nonneg _

theorem measurable_positiveEdgeWeight (e : EdgeIndex) :
    Measurable (fun ω => positiveEdgeWeight ω e) := by
  unfold positiveEdgeWeight
  split_ifs
  · exact (measurable_pi_apply (hEdge e.1)).coe_nnreal_real
  · exact (measurable_pi_apply (vEdge e.1)).coe_nnreal_real

theorem integrable_positiveEdgeWeight {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (e : EdgeIndex) :
    Integrable (fun ω => positiveEdgeWeight ω e) P := by
  unfold positiveEdgeWeight
  split_ifs <;> exact integrable_weight hP.moment _

theorem positiveEdgeWeight_shift (z : Vertex) (ω : Config) (e : EdgeIndex) :
    positiveEdgeWeight (latticeShift z ω) e = positiveEdgeWeight ω (e.1 + z, e.2) := by
  simp only [positiveEdgeWeight, latticeShift, edgeTranslate_hEdge, edgeTranslate_vEdge]

theorem integral_positiveEdgeWeight {P : Measure Config} (hP : IsTranslationInvariant P)
    (e : EdgeIndex) :
    (∫ ω, positiveEdgeWeight ω e ∂P) = ∫ ω, positiveEdgeWeight ω (0, e.2) ∂P := by
  have hmeas : AEStronglyMeasurable (fun ω => positiveEdgeWeight ω (0, e.2)) P :=
    (measurable_positiveEdgeWeight (0, e.2)).aestronglyMeasurable
  have h := integral_map (hP e.1).aemeasurable
    (show AEStronglyMeasurable (fun ω => positiveEdgeWeight ω (0, e.2))
      (P.map (latticeShift e.1)) from by rw [(hP e.1).map_eq]; exact hmeas)
  rw [(hP e.1).map_eq] at h
  simpa only [positiveEdgeWeight_shift, zero_add] using h.symm

/-- Finiteness of the extended sum is equivalent to real summability. -/
theorem summable_weights_iff (ω : Config) :
    Summable (fun e => edgeCoeff e * positiveEdgeWeight ω e) ↔
      (∑' e, ENNReal.ofReal (edgeCoeff e * positiveEdgeWeight ω e)) < ∞ := by
  constructor
  · intro h
    exact h.tsum_ofReal_ne_top.lt_top
  · intro h
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (edgeCoeff_pos _).le
      (positiveEdgeWeight_nonneg ω _))] using ENNReal.summable_toReal h.ne

theorem measurableSet_summable_weights :
    MeasurableSet {ω : Config | Summable (fun e => edgeCoeff e * positiveEdgeWeight ω e)} := by
  simp_rw [summable_weights_iff]
  exact measurableSet_lt (Measurable.tsum fun e =>
    (measurable_const.mul (measurable_positiveEdgeWeight e)).ennreal_ofReal) measurable_const

/-- Tonelli with stationary edge means proves almost-sure summability. -/
theorem ae_summable_weights (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, Summable (fun e => edgeCoeff e * positiveEdgeWeight ω e) := by
  let F : EdgeIndex → Config → ℝ := fun e ω => edgeCoeff e * positiveEdgeWeight ω e
  have hFm (e : EdgeIndex) : Measurable (F e) :=
    measurable_const.mul (measurable_positiveEdgeWeight e)
  have hFi (e : EdgeIndex) : Integrable (F e) P :=
    (integrable_positiveEdgeWeight hP e).const_mul (edgeCoeff e)
  have hnn (e : EdgeIndex) (ω : Config) : 0 ≤ F e ω :=
    mul_nonneg (edgeCoeff_pos e).le (positiveEdgeWeight_nonneg ω e)
  let Mh := ∫ ω, positiveEdgeWeight ω (0, 0) ∂P
  let Mv := ∫ ω, positiveEdgeWeight ω (0, 1) ∂P
  have hMh : 0 ≤ Mh := integral_nonneg fun ω => positiveEdgeWeight_nonneg ω _
  have hMv : 0 ≤ Mv := integral_nonneg fun ω => positiveEdgeWeight_nonneg ω _
  have hmean (e : EdgeIndex) : (∫ ω, positiveEdgeWeight ω e ∂P) ≤ Mh + Mv := by
    rw [integral_positiveEdgeWeight hP.ergodic.1]
    rcases e with ⟨x, i⟩
    fin_cases i
    · exact le_add_of_nonneg_right hMv
    · exact le_add_of_nonneg_left hMh
  have hsum : Summable (fun e => ∫ ω, F e ω ∂P) := by
    simp only [F, integral_const_mul]
    exact Summable.of_nonneg_of_le
      (fun e => mul_nonneg (edgeCoeff_pos e).le
        (integral_nonneg fun ω => positiveEdgeWeight_nonneg ω e))
      (fun e => mul_le_mul_of_nonneg_left (hmean e) (edgeCoeff_pos e).le)
      (summable_edgeCoeff.mul_right (Mh + Mv))
  have hfin : (∫⁻ ω, ∑' e, ENNReal.ofReal (F e ω) ∂P) ≠ ∞ := by
    rw [lintegral_tsum (fun e => (hFm e).ennreal_ofReal.aemeasurable)]
    have he (e : EdgeIndex) : (∫⁻ ω, ENNReal.ofReal (F e ω) ∂P) =
        ENNReal.ofReal (∫ ω, F e ω ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hFi e) (ae_of_all P (hnn e))).symm
    simp_rw [he]
    exact hsum.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum
    (fun e => (hFm e).ennreal_ofReal.aemeasurable)) hfin] with ω hω
  exact (summable_weights_iff ω).2 hω

/-- A fixed translate of the coefficients preserves convergence. -/
theorem summable_shifted_weights (z : Vertex) (ω : Config)
    (hω : Summable (fun e => edgeCoeff e * positiveEdgeWeight ω e)) :
    Summable (fun e => edgeCoeff (shiftEdge z e) * positiveEdgeWeight ω e) := by
  apply Summable.of_nonneg_of_le
    (fun e => mul_nonneg (edgeCoeff_pos _).le (positiveEdgeWeight_nonneg ω e)) _
    (hω.mul_left (Marked.shiftConst z))
  intro e
  calc
    edgeCoeff (shiftEdge z e) * positiveEdgeWeight ω e ≤
        (Marked.shiftConst z * edgeCoeff e) * positiveEdgeWeight ω e :=
      mul_le_mul_of_nonneg_right (Marked.edgeCoeff_shift_le z e) (positiveEdgeWeight_nonneg ω e)
    _ = Marked.shiftConst z * (edgeCoeff e * positiveEdgeWeight ω e) := (mul_assoc _ _ _)

/-- Reindexing identifies the shifted environment series with shifted coefficients. -/
theorem summable_weights_shift (z : Vertex) (ω : Config)
    (hω : Summable (fun e => edgeCoeff e * positiveEdgeWeight ω e)) :
    Summable (fun e => edgeCoeff e * positiveEdgeWeight (latticeShift z ω) e) := by
  let E : EdgeIndex ≃ EdgeIndex :=
    { toFun := fun e => (e.1 - z, e.2)
      invFun := fun e => (e.1 + z, e.2)
      left_inv := fun e => by simp only [sub_add_cancel]
      right_inv := fun e => by simp only [add_sub_cancel_right] }
  apply E.summable_iff.mp
  exact (summable_shifted_weights z ω hω).congr fun e => by
    change edgeCoeff (shiftEdge z e) * positiveEdgeWeight ω e =
      edgeCoeff (e.1 - z, e.2) * positiveEdgeWeight (latticeShift z ω) (e.1 - z, e.2)
    rw [positiveEdgeWeight_shift, sub_add_cancel]
    rfl

end Omega5Aux

open Omega5Aux in
 theorem Route.F700 : Stmt.F700 := by
  intro P _ hP
  refine ⟨measurableSet_summable_weights, ?_, ?_⟩
  · intro z
    ext ω
    change Summable (fun e => edgeCoeff e * positiveEdgeWeight (latticeShift z ω) e) ↔
      Summable (fun e => edgeCoeff e * positiveEdgeWeight ω e)
    constructor
    · intro hs
      simpa only [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero] using
        summable_weights_shift (-z) (latticeShift z ω) hs
    · exact summable_weights_shift z ω
  · exact (ae_summable_weights P hP)

end AhlbergHoffman.A2.PartF
