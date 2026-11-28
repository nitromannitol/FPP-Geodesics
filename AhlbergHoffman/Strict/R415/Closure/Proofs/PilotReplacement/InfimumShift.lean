/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.GraphShift
import Mathlib.Tactic

/-! # The crossing infima under the slot shift

For a world `w` of orientation `o` and `κ w` its shifted key, the coordinates of `κ w` at `q + δ`
are those of `w` at `q` moved by `a` columns, `a = k − (originColumn (κ w) − originColumn w)`
(`coordinates_slotShift`: `a = k` for a fixed key, `a = 0` for a translated transition world); wall
displacements move by `δ` (`displacement_wall_slotShift`), so centers at row `row` become centers
at row `row + a s` (`center_slotShift`). With the translated walls (`WallShift`) and the gauge identities the crossing data are
translated (`CrossingShift`), which gives `phasedInfimum_slotShift_eq`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem originColumn_worldKey (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ) :
    Gauges.originColumn I (Gauges.worldKey kind o z) = slabCoord I o (toPlane z) := by
  have h := congrArg Prod.fst (meshPoint_zero_key I kind o (toPlane z))
  simp only [Gauges.meshPoint, Gauges.origin_worldKey, Gauges.orientation_worldKey, toPlane_zero',
    sub_zero] at h
  simp only [Gauges.originColumn, Gauges.origin_worldKey, Gauges.orientation_worldKey]
  exact h

/-- **Coordinates under the slot shift.** -/
theorem coordinates_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) (q : Plane) :
    Links.coordinates I (transitionKeyShift.act (k • I.periods o) w) (q + toPlane (k • I.periods o)) =
      ((Links.coordinates I w q).1 + (1 - (I.plan.g.s : ℝ)^2) *
          ((k : ℝ) - (Gauges.originColumn I (transitionKeyShift.act (k • I.periods o) w) -
            Gauges.originColumn I w)),
        (Links.coordinates I w q).2 + ((k : ℝ) -
          (Gauges.originColumn I (transitionKeyShift.act (k • I.periods o) w) -
            Gauges.originColumn I w)) * (I.plan.g.s : ℝ)) := by
  rw [worldKey_of_orientation w hw]
  set x := Gauges.origin w
  set kind := w.1
  rw [keyShift_worldKey, Links.coordinates_eq_meshPoint, Links.coordinates_eq_meshPoint,
    meshPoint_general, meshPoint_general, originColumn_worldKey, originColumn_worldKey]
  have hδ := slabCoord_zsmul_periods I o k
  have hδ' : transCoord I o (toPlane (k • I.periods o)) = 0 := by
    rw [R418.toPlane_zsmul, transCoord_smul, transCoord_periods, mul_zero]
  split_ifs with hk
  · have h1 : q + toPlane (k • I.periods o) - toPlane (x + k • I.periods o) = q - toPlane x := by
      rw [R418.toPlane_add]; abel
    rw [h1, R418.toPlane_add, slabCoord_add, hδ]
    apply Prod.ext <;> simp only <;> ring
  · have h1 : q + toPlane (k • I.periods o) - toPlane x = (q - toPlane x) + toPlane (k • I.periods o) := by
      abel
    rw [h1, slabCoord_add, transCoord_add, hδ, hδ']
    apply Prod.ext <;> simp only <;> ring

/-- Wall displacements move by the slot displacement. -/
theorem displacement_wall_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) (j : ℤ) (ω : I.Ω) :
    Gauges.displacement I (Gauges.wallCopy I (transitionKeyShift.act (k • I.periods o) w) (j + k)) ω =
      Gauges.displacement I (Gauges.wallCopy I w j) (slotShift I o k ω) + k • I.periods o := by
  rw [worldKey_of_orientation w hw]
  have h1 : ∀ (w' : WorldKey) (j' : ℤ) (ω' : I.Ω), Gauges.displacement I (Gauges.wallCopy I w' j') ω' =
      wallPhaseOrigin I w' j' (Gauges.phase I (Gauges.wallCopy I w' j') ω') := fun _ _ _ => rfl
  rw [h1, h1, phase_slotShift_wall, wallPhaseOrigin_keyShift]

theorem cutParameter_translateRoad (R : ParametrizedWalk) (z : ℤ × ℤ) (t : ℝ) :
    cutParameter (P1.translateRoad R z) t = cutParameter R t := rfl

/-- **Centers under the slot shift.** -/
theorem center_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    Links.center I w j row (slotShift I o k ω) =
      Links.center I (transitionKeyShift.act (k • I.periods o) w) (j + k)
        (row + ((k : ℝ) - (Gauges.originColumn I (transitionKeyShift.act (k • I.periods o) w) -
          Gauges.originColumn I w)) * (I.plan.g.s : ℝ)) ω := by
  have hd := displacement_wall_slotShift I o k w hw j ω
  have hc := coordinates_slotShift I o k w hw
    (toPlane (Gauges.displacement I (Gauges.wallCopy I w j) (slotShift I o k ω)))
  simp only [Links.center, wall_slotShift_eq I o k w hw j ω, cutParameter_translateRoad, hd,
    R418.toPlane_add, hc]
  congr 1
  ring

theorem environment_slotShift' (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) (ω : I.Ω) :
    Gauges.environment I w (slotShift I o k ω) =
      Shape.shift (k • I.periods o)
        (Gauges.environment I (transitionKeyShift.act (k • I.periods o) w) ω) := by
  rw [worldKey_of_orientation w hw]
  exact environment_slotShift I w.1 o (Gauges.origin w) k ω

/-- The slot-shift crossing data. -/
theorem crossingShift_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    CrossingShift I w (transitionKeyShift.act (k • I.periods o) w) j (j + k) row
      (row + ((k : ℝ) - (Gauges.originColumn I (transitionKeyShift.act (k • I.periods o) w) -
          Gauges.originColumn I w)) * (I.plan.g.s : ℝ))
      (P1.translateRoad (Links.wall I (transitionKeyShift.act (k • I.periods o) w) (j + k) ω)
        (-(k • I.periods o)))
      (P1.translateRoad (Links.wall I (transitionKeyShift.act (k • I.periods o) w) (j + k + 1) ω)
        (-(k • I.periods o)))
      (Links.wall I (transitionKeyShift.act (k • I.periods o) w) (j + k) ω)
      (Links.wall I (transitionKeyShift.act (k • I.periods o) w) (j + k + 1) ω)
      (k • I.periods o)
      ((1 - (I.plan.g.s : ℝ)^2) * ((k : ℝ) -
        (Gauges.originColumn I (transitionKeyShift.act (k • I.periods o) w) -
          Gauges.originColumn I w)))
      (((k : ℝ) - (Gauges.originColumn I (transitionKeyShift.act (k • I.periods o) w) -
          Gauges.originColumn I w)) * (I.plan.g.s : ℝ)) where
  hv₀ i := (neg_add_cancel_right _ _).symm
  hv₁ i := (neg_add_cancel_right _ _).symm
  hc₀ := rfl
  hc₁ := rfl
  hcoord q := coordinates_slotShift I o k w hw q
  hcol := by
    simp only [Links.columnCoordinate]
    push_cast
    ring
  hrow := rfl

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- `phasedInfimum` as the infimum over its parametrized crossing class. -/
theorem phasedInfimum_eq_infOf (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    phasedInfimum hPF hp hMoment hμ I w j row ω =
      infOf I w j row (Gauges.environment I w ω)
        (phasedMarkedGauge hPF hp hMoment hμ I w j ω)
        (phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω)
        (Links.wall I w j ω) (Links.wall I w (j + 1) ω)
        (Links.center I w j row ω) (Links.center I w (j + 1) row ω) := by
  unfold phasedInfimum infOf
  exact ((crossingEquiv I w j row ω).iInf_congr fun _ => rfl)

/-- **The crossing infima under the slot shift.** -/
theorem phasedInfimum_slotShift_eq (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω)
    (hg : ∀ w : WorldKey, Gauges.orientation w = o → ∀ j K : ℤ,
      phasedMarkedGauge hPF hp hMoment hμ I w j (slotShift I o k ω) K =
        phasedMarkedGauge hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) (j + k)
          ω K)
    (w : WorldKey) (hw : Gauges.orientation w = o) (j : ℤ) (row : ℝ) :
    phasedInfimum hPF hp hMoment hμ I w j row (slotShift I o k ω) =
      phasedInfimum hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) (j + k)
        (row + ((k : ℝ) - (Gauges.originColumn I (transitionKeyShift.act (k • I.periods o) w) -
          Gauges.originColumn I w)) * (I.plan.g.s : ℝ)) ω := by
  have e1 : j + 1 + k = j + k + 1 := by ring
  have hg0 : phasedMarkedGauge hPF hp hMoment hμ I w j (slotShift I o k ω) =
      phasedMarkedGauge hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) (j + k) ω :=
    funext (hg w hw j)
  have hg1 : phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) (slotShift I o k ω) =
      phasedMarkedGauge hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w)
        (j + k + 1) ω := by
    rw [← e1]
    exact funext (hg w hw (j + 1))
  have hW1 : Links.wall I w (j + 1) (slotShift I o k ω) =
      P1.translateRoad (Links.wall I (transitionKeyShift.act (k • I.periods o) w) (j + k + 1) ω)
        (-(k • I.periods o)) := by
    rw [← e1]
    exact wall_slotShift_eq I o k w hw (j + 1) ω
  have hc1 : Links.center I w (j + 1) row (slotShift I o k ω) =
      Links.center I (transitionKeyShift.act (k • I.periods o) w) (j + k + 1)
        (row + ((k : ℝ) - (Gauges.originColumn I (transitionKeyShift.act (k • I.periods o) w) -
          Gauges.originColumn I w)) * (I.plan.g.s : ℝ)) ω := by
    rw [← e1]
    exact center_slotShift I o k w hw (j + 1) row ω
  rw [phasedInfimum_eq_infOf, phasedInfimum_eq_infOf, hg0, hg1, wall_slotShift_eq I o k w hw j ω, hW1,
    center_slotShift I o k w hw j row ω, hc1, environment_slotShift' I o k w hw ω]
  exact ((crossingShift_slotShift I o k w hw j row ω).infOf_eq rfl _ _).symm

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
