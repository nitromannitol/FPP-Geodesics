/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.OrderedSupport
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Family

/-! # Reduction preserves the actual crossing restrictions

Endpoints and
their wall occurrences stay fixed. The bounded band and strip are convex,
and the all-pairs drawdown bound is inherited through ordered sublists.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}

open AhlbergHoffman.Strict.R415.Integrator

theorem coordinates_segmentPoint (I : Run P p S) (w : WorldKey) (a b : Plane) (θ : unitInterval) :
    Links.coordinates I w (Links.segmentPoint (a, b) θ) =
      ((1 - (θ : ℝ)) * (Links.coordinates I w a).1 + (θ : ℝ) * (Links.coordinates I w b).1,
        (1 - (θ : ℝ)) * (Links.coordinates I w a).2 + (θ : ℝ) * (Links.coordinates I w b).2) := by
  have he : (1 / (I.n : ℝ)) • (Links.segmentPoint (a, b) θ - toPlane (Gauges.origin w)) =
      (1 - (θ : ℝ)) • ((1 / (I.n : ℝ)) • (a - toPlane (Gauges.origin w))) +
        (θ : ℝ) • ((1 / (I.n : ℝ)) • (b - toPlane (Gauges.origin w))) := by
    unfold Links.segmentPoint
    module
  simp only [Links.coordinates, he, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  ring

def crossingRegion (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) : Set Plane :=
  {x | |(Links.coordinates I w x).2 - row| ≤ (I.plan.g.s : ℝ) / 50 ∧
    (Links.columnCoordinate I w j) * (1 - (I.plan.g.s : ℝ)^2) - (I.plan.g.s : ℝ) / 20 ≤ (Links.coordinates I w x).1 ∧
    (Links.coordinates I w x).1 ≤ ((Links.columnCoordinate I w j) + 1) * (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20}

theorem segmentPoint_mem_crossingRegion (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ)
    {a b : Plane} (ha : a ∈ crossingRegion I w j row) (hb : b ∈ crossingRegion I w j row)
    (θ : unitInterval) : Links.segmentPoint (a, b) θ ∈ crossingRegion I w j row := by
  change |(Links.coordinates I w (Links.segmentPoint (a, b) θ)).2 - row| ≤ _ ∧ _
  rw [coordinates_segmentPoint]
  have hla := (abs_le.mp ha.1).1
  have hua := (abs_le.mp ha.1).2
  have hlb := (abs_le.mp hb.1).1
  have hub := (abs_le.mp hb.1).2
  have hlo := le_convex_combination θ hla hlb
  have hhi := convex_combination_le θ hua hub
  have he : (1 - (θ : ℝ)) * (Links.coordinates I w a).2 +
      (θ : ℝ) * (Links.coordinates I w b).2 - row =
      (1 - (θ : ℝ)) * ((Links.coordinates I w a).2 - row) +
        (θ : ℝ) * ((Links.coordinates I w b).2 - row) := by ring
  refine ⟨abs_le.mpr ⟨?_, ?_⟩,
    le_convex_combination θ ha.2.1 hb.2.1, convex_combination_le θ ha.2.2 hb.2.2⟩
  · linarith only [hlo, he]
  · linarith only [hhi, he]

theorem pointSupport_mem_crossingRegion {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω : I.Ω}
    (c : Links.Crossing I w j row ω) : ∀ a ∈ pointSupport c.path, a ∈ crossingRegion I w j row := by
  intro a ha
  rcases mem_pointSupport_start_or_end c.path ha with rfl | ⟨i, rfl⟩
  · change walkPoint (Links.wall I w j ω) c.leftOccurrence ∈ crossingRegion I w j row
    exact ⟨c.endpoint_band _ (Or.inl rfl), c.endpoint_strip _ (Or.inl rfl)⟩
  · have hb := c.band i 1
    have hs := c.strip i 1
    rw [segmentPoint_one] at hb hs
    exact ⟨hb, hs⟩

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- An actual crossing can be reduced with both attachment occurrences
fixed. The cost decreases and every internal retained point is a lattice
vertex. No tracking event or positive-weight assumption is needed. -/
theorem exists_reduced_crossing (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c : Links.Crossing I w j row ω) :
    ∃ d : Links.Crossing I w j row ω,
      d.leftOccurrence = c.leftOccurrence ∧ d.rightOccurrence = c.rightOccurrence ∧
      (MetricGraph.support d.path).Nodup ∧
      Links.cost hPF hp hMoment hμ I w j row ω d ≤ Links.cost hPF hp hMoment hμ I w j row ω c ∧
      ∀ a ∈ MetricGraph.support d.path,
        a = Roads.walkPointGraph (Links.wall I w j ω) d.leftOccurrence ∨
        a = Roads.walkPointGraph (Links.wall I w (j + 1) ω) d.rightOccurrence ∨
        ∃ z : ℤ × ℤ, a.val = toPlane z := by
  obtain ⟨q, hsub, hnd, hcost, hvertices⟩ := exists_reduced_route (Gauges.environment I w ω) c.path
  have hpointsub : (pointSupport q).Sublist (pointSupport c.path) := hsub.map Subtype.val
  have hregion : ∀ a ∈ pointSupport q, a ∈ crossingRegion I w j row :=
    fun a ha => pointSupport_mem_crossingRegion c a (hpointsub.subset ha)
  have hpair := (pairwise_pointSupport_of_drawdown (fun x => (Links.coordinates I w x).1)
    ((I.plan.g.s : ℝ) / 20) c.path c.drawdown).sublist hpointsub
  have hback : 0 ≤ (I.plan.g.s : ℝ) / 20 := le_of_lt (div_pos (by exact_mod_cast I.plan.g.s_pos) (by norm_num))
  have hdraw := drawdown_of_pairwise_pointSupport (fun x => (Links.coordinates I w x).1) hback
    (fun a b θ => congrArg Prod.fst (coordinates_segmentPoint I w a b θ)) q hpair
  let d : Links.Crossing I w j row ω := {
    leftOccurrence := c.leftOccurrence
    rightOccurrence := c.rightOccurrence
    left_window := c.left_window
    right_window := c.right_window
    path := q
    endpoint_band := c.endpoint_band
    endpoint_strip := c.endpoint_strip
    endpoint_drawdown := c.endpoint_drawdown
    band := fun i θ => (segmentPoint_mem_crossingRegion I w j row
      (hregion _ (segment_endpoints_mem_pointSupport q i).1)
      (hregion _ (segment_endpoints_mem_pointSupport q i).2) θ).1
    strip := fun i θ => (segmentPoint_mem_crossingRegion I w j row
      (hregion _ (segment_endpoints_mem_pointSupport q i).1)
      (hregion _ (segment_endpoints_mem_pointSupport q i).2) θ).2
    drawdown := hdraw
  }
  refine ⟨d, rfl, rfl, hnd, ?_, hvertices⟩
  have hc : (metricGraphWalkCost (Gauges.environment I w ω) q : ℝ) ≤
      (metricGraphWalkCost (Gauges.environment I w ω) c.path : ℝ) := NNReal.coe_le_coe.mpr hcost
  dsimp only [d, Links.cost]
  linarith only [hc]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
