/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.FluxIdentityCell
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.FluxIdentity
import Mathlib.MeasureTheory.Function.L2Space
public import AhlbergHoffman.A2.PartB.CornerFlux.Current
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Velocity, displacement, and the signed cell observable

Helpers for the marked flux identity. Invariance under the translated predecessor
identifies the cell integral with minus twice the vertical mean displacement.
Uniqueness of velocity transfers the mean identity for the velocity to any almost-everywhere velocity.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCrossingAux

/-- The marked predecessor moves to the cell across the paired edge. -/
theorem markedZ_one_eq_step {D : MarkedVarData} (ξ : MarkedState D) :
    markedZ D ξ 1 = step (predEdge (Profile (D.bAt ξ.ρ) ξ.ω ξ.t) ξ.s ξ.q ξ.i) := by
  rw [markedZ, markedAt_one, markedPerm_apply]
  change (ξ.q + step (predEdge (Profile (D.bAt ξ.ρ) ξ.ω ξ.t) ξ.s ξ.q ξ.i)) - ξ.q = _
  exact add_sub_cancel_left _ _

/-- Projection onto the vertical coordinate. -/
theorem inner_toPlane_vertical (z : Vertex) :
    inner ℝ (toPlane z) (toPlane (0, 1)) = (z.2 : ℝ) := by
  simp [inner_plane, toPlane]

/-- The cell observable differs from the vertical predecessor displacement by the outgoing step. -/
theorem cellVerticalDifference_marked {D : MarkedVarData} (ξ : MarkedState D) :
    cellVerticalDifference ξ.state = (verticalStep ξ.i : ℝ) -
      inner ℝ (toPlane (markedZ D ξ 1)) (toPlane (0, 1)) := by
  rw [markedZ_one_eq_step, inner_toPlane_vertical]
  rfl

/-- Each displacement has norm at most one. -/
theorem markedZ_one_norm_le {D : MarkedVarData} (ξ : MarkedState D) :
    ‖toPlane (markedZ D ξ 1)‖ ≤ 1 := by
  rw [markedZ_one_eq_step]
  generalize predEdge (Profile (D.bAt ξ.ρ) ξ.ω ξ.t) ξ.s ξ.q ξ.i = i
  fin_cases i <;> simp [step, toPlane, EuclideanSpace.norm_eq]

/-- The outgoing vertical coordinate is a bounded measurable observable. -/
theorem integrable_marked_verticalStep {D : MarkedVarData} (M : Measure (MarkedState D))
    [IsFiniteMeasure M] : Integrable (fun ξ => (verticalStep ξ.i : ℝ)) M := by
  have hm : Measurable (fun ξ : MarkedState D => (verticalStep ξ.i : ℝ)) :=
    (measurable_of_countable (fun i : Fin 4 => (verticalStep i : ℝ))).comp (measurable_marked_coord D).snd.snd.snd.snd.snd
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  apply ae_of_all
  intro ξ
  generalize ξ.i = i
  fin_cases i <;> norm_num [verticalStep, step]

/-- Translating the predecessor keeps its edge and reverses the paired edge step. -/
theorem verticalStep_markedStep {D : MarkedVarData} (ξ : MarkedState D)
    (ht : Cur.TransAt (D.lAt ξ.ρ) (D.bAt ξ.ρ)
      (crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q ξ.ω ξ.t) :
    (verticalStep (markedStep D ξ).i : ℝ) =
      -inner ℝ (toPlane (markedZ D ξ 1)) (toPlane (0, 1)) := by
  rw [markedZ_one_eq_step, inner_toPlane_vertical]
  change (verticalStep (translatedPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).i : ℝ) = _
  rw [translatedPredecessor_of ht]
  change ((step (predEdge (Profile (D.bAt ξ.ρ) ξ.ω ξ.t) ξ.s ξ.q ξ.i + 2)).2 : ℝ) = _
  rw [step_add_two]
  exact Int.cast_neg _

/-- Invariance identifies the mean cell observable with minus twice the mean displacement. -/
theorem integral_cellVerticalDifference_marked {D : MarkedVarData}
    {M : Measure (MarkedState D)} [IsFiniteMeasure M]
    (hm : AEMeasurable (markedStep D) M) (hmap : M.map (markedStep D) = M)
    (hz : AEMeasurable (fun ξ => markedZ D ξ 1) M)
    (ht : ∀ᵐ ξ ∂M, Cur.TransAt (D.lAt ξ.ρ) (D.bAt ξ.ρ)
      (crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q ξ.ω ξ.t) :
    Integrable (fun ξ => cellVerticalDifference ξ.state) M ∧
      (∫ ξ, cellVerticalDifference ξ.state ∂M) =
        -2 * ∫ ξ, inner ℝ (toPlane (markedZ D ξ 1)) (toPlane (0, 1)) ∂M := by
  have hi := integrable_marked_verticalStep M
  have hzP : Integrable (fun ξ => toPlane (markedZ D ξ 1)) M :=
    Integrable.of_bound ((measurable_of_countable toPlane).comp_aemeasurable hz).aestronglyMeasurable 1
      (ae_of_all _ markedZ_one_norm_le)
  have hzI : Integrable (fun ξ => inner ℝ (toPlane (markedZ D ξ 1)) (toPlane (0, 1))) M :=
    hzP.inner_const _
  have he : (fun ξ => (verticalStep (markedStep D ξ).i : ℝ)) =ᵐ[M]
      (fun ξ => -inner ℝ (toPlane (markedZ D ξ 1)) (toPlane (0, 1))) :=
    ht.mono (fun ξ hξ => verticalStep_markedStep ξ hξ)
  have hsum : (∫ ξ, (verticalStep ξ.i : ℝ) ∂M) =
      -(∫ ξ, inner ℝ (toPlane (markedZ D ξ 1)) (toPlane (0, 1)) ∂M) := by
    have hmi : AEStronglyMeasurable (fun ξ => (verticalStep ξ.i : ℝ)) (M.map (markedStep D)) := by
      rw [hmap]
      exact hi.aestronglyMeasurable
    have hh := integral_map (f := fun ξ => (verticalStep ξ.i : ℝ)) hm hmi
    rw [hmap] at hh
    rw [hh, integral_congr_ae he, integral_neg]
  have hecell := ae_of_all M cellVerticalDifference_marked
  refine ⟨(hi.sub hzI).congr (hecell.mono fun ξ hξ => hξ.symm), ?_⟩
  rw [integral_congr_ae hecell, integral_sub hi hzI, hsum]
  ring

/-- Uniqueness transfers the mean identity to any almost-everywhere velocity. -/
theorem integral_markedVelocity_vertical {D : MarkedVarData} {M : Measure (MarkedState D)}
    {V W : MarkedState D → Plane} (hWint : Integrable W M)
    (hW : ∀ᵐ ξ ∂M, HasMarkedVelocity D ξ (W ξ))
    (hV : ∀ᵐ ξ ∂M, HasMarkedVelocity D ξ (V ξ))
    (hz : Integrable (fun ξ => toPlane (markedZ D ξ 1)) M)
    (hmean : (∫ ξ, W ξ ∂M) = ∫ ξ, toPlane (markedZ D ξ 1) ∂M) :
    Integrable (fun ξ => inner ℝ (V ξ) (toPlane (0, 1))) M ∧
      (∫ ξ, inner ℝ (V ξ) (toPlane (0, 1)) ∂M) =
        ∫ ξ, inner ℝ (toPlane (markedZ D ξ 1)) (toPlane (0, 1)) ∂M := by
  have he : V =ᵐ[M] W := by
    filter_upwards [hV, hW] with ξ hv hw
    exact markedVelocity_unique_of_tendsto hv hw
  have hI : Integrable (fun ξ => inner ℝ (V ξ) (toPlane (0, 1))) M :=
    (hWint.congr he.symm).inner_const _
  refine ⟨hI, ?_⟩
  calc
    (∫ ξ, inner ℝ (V ξ) (toPlane (0, 1)) ∂M) =
        inner ℝ (toPlane (0, 1)) (∫ ξ, W ξ ∂M) := by
      rw [← integral_inner hWint]
      apply integral_congr_ae
      filter_upwards [he] with ξ hξ
      rw [hξ, real_inner_comm]
    _ = inner ℝ (toPlane (0, 1)) (∫ ξ, toPlane (markedZ D ξ 1) ∂M) := by rw [hmean]
    _ = _ := by
      rw [← integral_inner hz]
      exact integral_congr_ae (ae_of_all _ fun ξ => real_inner_comm _ _)

end MarkedCrossingAux
end AhlbergHoffman.A2.PartF
