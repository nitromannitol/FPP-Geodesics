/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Core.Metric

/-!
# A ray lies in the prefix-limit set of each of its directions
Part III, Section 4.2 ("every ray with one prescribed direction u is in the corresponding family by testing its own vertices tending to u"), Part III, Section 4.3.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **A ray lies in the prefix-limit set of each of its directions** (Part III, Sections 4.2 and 4.3). On a
metric configuration, a ray from `x` with accumulation direction `u` belongs to `D_x({u})`. -/
theorem ray_mem_prefixLimitSet (ω : Config) (hω : IsMetricConfig ω) (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ)
    (hg : g ∈ rays ω x) (u : Plane) (hu : u ∈ dir g) : g ∈ prefixLimitSet ω x {u} := by
  obtain ⟨hg0, hr⟩ := hg
  subst hg0
  obtain ⟨hadj, hgeo⟩ := hr
  have hinj : Function.Injective g := (Glue.isRay_planar hω.1 ⟨hadj, hgeo⟩).injective
  rw [mem_prefixLimitSet_iff]
  intro m j
  -- the ray eventually leaves the finite box `max |z.1| |z.2| ≤ j + 1`
  have hbox : {z : ℤ × ℤ | max |z.1| |z.2| ≤ ((j + 1 : ℕ) : ℤ)}.Finite := by
    refine ((Set.finite_Icc (-((j + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ)).prod
      (Set.finite_Icc (-((j + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ))).subset ?_
    rintro ⟨a, b⟩ hab
    simp only [Set.mem_ofPred_eq, max_le_iff, abs_le] at hab
    exact ⟨⟨hab.1.1, hab.1.2⟩, ⟨hab.2.1, hab.2.2⟩⟩
  obtain ⟨M, hM⟩ := (hbox.preimage hinj.injOn).bddAbove
  have hev : ∀ᶠ k in atTop, M < k ∧ ((j + 1 : ℕ) : ℤ) < max |(g k).1| |(g k).2| := by
    filter_upwards [eventually_gt_atTop M] with k hk
    refine ⟨hk, lt_of_not_ge fun hle => ?_⟩
    exact absurd (hM (show k ∈ _ from hle)) (not_le_of_gt hk)
  have hclu := (mapClusterPt_iff_frequently.1 hu.2) (Metric.ball u (1 / ((j + 1 : ℕ) : ℝ)))
    (Metric.ball_mem_nhds u (by positivity))
  obtain ⟨k, hk, hkb⟩ := (hclu.and_eventually (hev.and (eventually_gt_atTop m))).exists
  refine ⟨g k, ⟨hkb.1.2, ?_⟩, Glue.rayPrefix g hadj k, Glue.isGeodesic_rayPrefix hadj hgeo k, ?_, ?_⟩
  · rw [Metric.infDist_singleton]
    exact Metric.mem_ball.1 hk
  · rw [Glue.length_rayPrefix]
    exact hkb.2
  · intro i hi
    have hlen : i ≤ (Glue.rayPrefix g hadj k).length := by
      rw [Glue.length_rayPrefix]; omega
    rw [SimpleGraph.Walk.getVert_eq_support_getElem _ hlen]
    simp only [Glue.support_rayPrefix, List.getElem_map, List.getElem_range]

end AhlbergHoffman.A2.Prescribed
