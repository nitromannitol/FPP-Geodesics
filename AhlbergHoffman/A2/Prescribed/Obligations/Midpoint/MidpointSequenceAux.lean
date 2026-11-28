/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.ExcessDiverges
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Infra.Shape.Norm
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Infra.RayGlue
public import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Helpers for the midpoint decay along deterministic sequences

* `midpointSeq_measurableSet_visit`: the event that a geodesic from `x` to `z` visits `0` is
  measurable (countably many walks, measurable walk cost and passage time).
* `midpointSeq_not_visit_of_excess_pos`: a positive additive excess at `0` excludes a geodesic
  through `0` (splitting a geodesic walk at `0`).
* `midpointSeq_tendsto_of_unitDir`: for escaping deterministic sequences whose directions
  converge to a unit vector, the probabilities of the visit event tend to `0`.
-/

public section

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace AhlbergHoffman.A2.Prescribed

private instance midpointSeqCountableWalk (u v : ℤ × ℤ) : Countable (grid.Walk u v) :=
  SimpleGraph.Walk.support_injective.countable

/-- The event that some geodesic from `x` to `z` visits the origin is measurable. -/
theorem midpointSeq_measurableSet_visit (x z : ℤ × ℤ) :
    MeasurableSet {ω : Config | ∃ p : grid.Walk x z, IsGeodesic ω p ∧
      (0 : ℤ × ℤ) ∈ p.support} := by
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun p => ?_
  have h1 : MeasurableSet {ω : Config | IsGeodesic ω p} :=
    measurableSet_eq_fun (Shape.measurable_walkCost p) (Shape.measurable_passageTime x z)
  by_cases h0 : (0 : ℤ × ℤ) ∈ p.support
  · simpa [h0] using h1
  · simp [h0]

/-- A positive additive excess at the origin excludes a geodesic through the origin. -/
theorem midpointSeq_not_visit_of_excess_pos {ω : Config} {x z : ℤ × ℤ}
    (h : (passageTime ω x z : ℝ) <
      (passageTime ω x 0 : ℝ) + (passageTime ω 0 z : ℝ)) :
    ¬ ∃ p : grid.Walk x z, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support := by
  rintro ⟨p, hp, h0⟩
  have hsplit := p.take_spec h0
  have hcost : walkCost ω p =
      walkCost ω (p.takeUntil 0 h0) + walkCost ω (p.dropUntil 0 h0) := by
    conv_lhs => rw [← hsplit]
    exact Glue.walkCost_append ω _ _
  have h1 : passageTime ω x 0 ≤ walkCost ω (p.takeUntil 0 h0) :=
    Shape.passageTime_le_walkCost ω _
  have h2 : passageTime ω 0 z ≤ walkCost ω (p.dropUntil 0 h0) :=
    Shape.passageTime_le_walkCost ω _
  have h3 : passageTime ω x 0 + passageTime ω 0 z ≤ passageTime ω x z := by
    have hp' : walkCost ω p = passageTime ω x z := hp
    rw [← hp', hcost]
    exact add_le_add h1 h2
  have h4 : (passageTime ω x 0 : ℝ) + (passageTime ω 0 z : ℝ) ≤ (passageTime ω x z : ℝ) := by
    exact_mod_cast h3
  linarith

/-- The sup norm of a lattice point is at most its Euclidean norm. -/
theorem midpointSeq_le_norm_toPlane {n : ℕ} {v : ℤ × ℤ}
    (h : (n : ℤ) ≤ max |v.1| |v.2|) : (n : ℝ) ≤ ‖toPlane v‖ := by
  rcases le_max_iff.1 h with h1 | h1
  · have h2 : (n : ℝ) ≤ |(v.1 : ℝ)| := by exact_mod_cast h1
    exact h2.trans (Shape.abs_fst_le_norm_toPlane v)
  · have h2 : (n : ℝ) ≤ |(v.2 : ℝ)| := by exact_mod_cast h1
    exact h2.trans (Shape.abs_snd_le_norm_toPlane v)

/-- The normalized point has norm at most one. -/
theorem midpointSeq_norm_unitDir_le (v : ℤ × ℤ) : ‖unitDir v‖ ≤ 1 := by
  unfold unitDir
  rw [norm_smul, norm_inv, norm_norm]
  by_cases h : ‖toPlane v‖ = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

/-- The normalized point of a nonzero lattice point has norm one. -/
theorem midpointSeq_norm_unitDir_eq_one {v : ℤ × ℤ} (h : 1 ≤ max |v.1| |v.2|) :
    ‖unitDir v‖ = 1 := by
  have h1 : (1 : ℝ) ≤ ‖toPlane v‖ := by
    simpa using midpointSeq_le_norm_toPlane (n := 1) (v := v) (by simpa using h)
  have h2 : ‖toPlane v‖ ≠ 0 := by linarith
  unfold unitDir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h2]

/-- **Midpoint decay along escaping sequences with converging directions**: for deterministic
sequences `x_k, z_k` with sup norms tending to infinity and `z_k / |z_k| → u`, the probability that
a geodesic from `x_k` to `z_k` visits the origin tends to `0`. -/
theorem midpointSeq_tendsto_of_unitDir (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (x z : ℕ → ℤ × ℤ)
    (hx : Tendsto (fun k => max |(x k).1| |(x k).2|) atTop atTop)
    (hz : Tendsto (fun k => max |(z k).1| |(z k).2|) atTop atTop)
    (u : Plane) (hu : ‖u‖ = 1) (hdir : Tendsto (fun k => unitDir (z k)) atTop (𝓝 u)) :
    Tendsto (fun k => P {ω | ∃ p : grid.Walk (x k) (z k), IsGeodesic ω p ∧
      (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0) := by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hae := excess_diverges P hP μ hμ u hu
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
    (A := (∅ : Set Config)) MeasurableSet.empty
    (As := fun k => {ω : Config | ∃ p : grid.Walk (x k) (z k), IsGeodesic ω p ∧
      (0 : ℤ × ℤ) ∈ p.support})
    (fun k => midpointSeq_measurableSet_visit (x k) (z k)) ?_
  · simpa using hlim
  filter_upwards [hae] with ω hω
  obtain ⟨j, hj⟩ := hω (0 : ℤ × ℤ) (0 : ℝ)
  have hxj : ∀ᶠ k in atTop, (j : ℤ) ≤ max |(x k).1| |(x k).2| := hx.eventually_ge_atTop _
  have hzj : ∀ᶠ k in atTop, (j : ℤ) ≤ max |(z k).1| |(z k).2| := hz.eventually_ge_atTop _
  have hdj : ∀ᶠ k in atTop, ‖unitDir (z k) - u‖ < 1 / ((j : ℝ) + 1) := by
    have := Metric.tendsto_nhds.1 hdir (1 / ((j : ℝ) + 1)) (by positivity)
    simpa [dist_eq_norm] using this
  filter_upwards [hxj, hzj, hdj] with k h1 h2 h3
  simp only [Set.mem_empty_iff_false, iff_false]
  apply midpointSeq_not_visit_of_excess_pos
  have := hj (x k) (z k) (by rw [sub_zero]; exact midpointSeq_le_norm_toPlane h1)
    (by rw [sub_zero]; exact midpointSeq_le_norm_toPlane h2) (by rw [sub_zero]; exact h3)
  linarith

end AhlbergHoffman.A2.Prescribed
