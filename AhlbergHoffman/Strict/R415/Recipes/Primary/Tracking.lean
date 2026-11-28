/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Primary.Arms
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Meetings
import AhlbergHoffman.R418.Basic.Plane

/-! # Almost surely every canonical cut is an actual window meeting

The cut `c_i` is given by the local occurrence rule, with baseline parameter `i + O(r)` and
wall height `is + O(r)`. A phased wall is a lattice translate of the wall rule for
sufficiently divisible `n`.

Every road of the construction is the input rule applied to a world input that has
exactly the input road's law (`World.measurePreserving_input`,
`World.measurePreserving_translated_input`), so the input's a.e. tracking transfers to
the world. A phased wall is the translate by `jA + φ_j B`; this is a lattice translation
when the phase denominator divides the wall period (`PhaseExact`). Tracking of the
baseline and of all walls then gives every canonical meeting
(`primaryMeetings_of_sourceTracking`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Primary

open Integrator Deterministic.Slots

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}
  (I : Run P p S)

/-! ### The geometry of a direction -/

theorem geometry_s (o : Fin 2) : (geometry I o).s = I.plan.g.s := by
  unfold geometry
  split_ifs <;> rfl

theorem geometry_s_real (o : Fin 2) : ((geometry I o).s : ℝ) = slope I := by
  rw [geometry_s]
  rfl

theorem slope_nonneg : 0 ≤ slope I := by
  have := I.plan.g.s_pos
  unfold slope
  exact_mod_cast this.le

theorem norm_geometry_frame (o : Fin 2) (x : Plane) :
    ‖(geometry I o).frame x‖ = ‖I.plan.g.frame x‖ := by
  unfold geometry
  split_ifs
  · rfl
  · exact norm_swapGeometry_frame _ x

theorem periods_zero : I.periods 0 = Classical.choose I.roads.2.1.period_lattice := rfl

theorem periods_one : I.periods 1 = Classical.choose I.roads.2.2.period_lattice := rfl

theorem toPlane_improvedPeriod (o : Fin 2) :
    toPlane (improvedPeriod I o) = (I.n : ℝ) • Roads.directionA (geometry I o) := by
  fin_cases o
  · change toPlane (I.periods 0) = _
    rw [periods_zero, Classical.choose_spec I.roads.2.1.period_lattice]
    rfl
  · change toPlane (I.periods 1) = _
    rw [periods_one, Classical.choose_spec I.roads.2.2.period_lattice]
    change _ = (I.n : ℝ) • Roads.directionA (swapGeometry I.plan.g)
    rw [directionA_swapGeometry]

theorem toPlane_wallPeriod (o : Fin 2) :
    toPlane (wallPeriod I o) = (I.n : ℝ) • Roads.directionB (geometry I o) := by
  fin_cases o
  · change toPlane (I.periods 1) = _
    rw [periods_one, Classical.choose_spec I.roads.2.2.period_lattice]
    rfl
  · change toPlane (I.periods 0) = _
    rw [periods_zero, Classical.choose_spec I.roads.2.1.period_lattice]
    change _ = (I.n : ℝ) • Roads.directionB (swapGeometry I.plan.g)
    rw [directionB_swapGeometry]

/-- The phase denominator divides the wall period, so a phase unit is a lattice step
(`n` is restricted to sufficiently divisible integers). -/
def PhaseExact (o : Fin 2) : Prop :=
  ((I.plan.phaseSize : ℕ) : ℤ) ∣ (wallPeriod I o).1 ∧
    ((I.plan.phaseSize : ℕ) : ℤ) ∣ (wallPeriod I o).2

theorem phaseSize_smul_phaseStep (o : Fin 2) (h : PhaseExact I o) :
    ((I.plan.phaseSize : ℕ) : ℤ) • phaseStep I o = wallPeriod I o := by
  obtain ⟨h1, h2⟩ := h
  apply Prod.ext
  · change ((I.plan.phaseSize : ℕ) : ℤ) * ((wallPeriod I o).1 / ((I.plan.phaseSize : ℕ) : ℤ)) = _
    exact Int.mul_ediv_cancel' h1
  · change ((I.plan.phaseSize : ℕ) : ℤ) * ((wallPeriod I o).2 / ((I.plan.phaseSize : ℕ) : ℤ)) = _
    exact Int.mul_ediv_cancel' h2

theorem toPlane_phaseStep (o : Fin 2) (h : PhaseExact I o) :
    toPlane (phaseStep I o) =
      ((I.n : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) • Roads.directionB (geometry I o) := by
  have hm : (((I.plan.phaseSize : ℕ) : ℤ) : ℝ) ≠ 0 := by
    have := I.plan.phaseSize.pos
    positivity
  have he := congrArg toPlane (phaseSize_smul_phaseStep I o h)
  rw [R418.toPlane_zsmul, toPlane_wallPeriod] at he
  have he' := congrArg (fun x => ((((I.plan.phaseSize : ℕ) : ℤ) : ℝ))⁻¹ • x) he
  simp only [smul_smul, inv_mul_cancel₀ hm, one_smul] at he'
  rw [he']
  push_cast
  rw [div_eq_inv_mul]

/-! ### Tracking of the input rules and its transfer to the world -/

theorem ae_improvedRule_tracking (o : Fin 2) :
    letI := I.U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi I.U.law)), ∀ u : ℝ,
      ‖(geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint (improvedRule I o q) u -
        (improvedRule I o q).1.2 u • Roads.directionA (geometry I o))‖ ≤ slope I / 1000 := by
  let := I.U.sampleMeasurable
  by_cases ho : o = 0
  · simp only [geometry, improvedRule, ho, ↓reduceIte]
    exact I.roads.2.1.tracking
  · simp only [geometry, improvedRule, ho, ↓reduceIte]
    filter_upwards [I.roads.2.2.tracking] with q hq u
    rw [norm_swapGeometry_frame, directionA_swapGeometry]
    exact hq u

theorem ae_wallRule_tracking (o : Fin 2) :
    letI := I.U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi I.U.law)), ∀ u : ℝ,
      ‖(geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint (wallRule I o q) u -
        (wallRule I o q).1.2 u • Roads.directionB (geometry I o))‖ ≤ slope I / 1000 := by
  let := I.U.sampleMeasurable
  by_cases ho : o = 0
  · simp only [geometry, wallRule, ho, ↓reduceIte]
    exact I.roads.2.2.tracking
  · simp only [geometry, wallRule, ho, ↓reduceIte]
    filter_upwards [I.roads.2.1.tracking] with q hq u
    rw [norm_swapGeometry_frame, directionB_swapGeometry]
    exact hq u

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

end AhlbergHoffman.Strict.R415.Recipes.Primary
