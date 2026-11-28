/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.CornerApproximationAuxGeometry

/-!
# Smooth directions approximating a corner endpoint
Part III, Section 4.3 (subsec:means: one-sided derivatives f'_+(s) = max_{r in I} r(b), f'_-(s) = min_{r in I} r(b); deterministic smooth directions u_i -> u with forms s_i -> r).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Smooth directions approximating a corner endpoint** (Part III, Section 4.3). For a corner
direction `u` and an endpoint `r` of the supporting segment `I_{u/μ(u)}`, there are smooth directions `v n → u` whose
unique supporting forms `s n` tend to `r`. -/
theorem exists_smooth_directions_tendsto_endpoint (μ : PlaneNorm) (u : Plane)
    (hu : IsCornerDirection μ u) (r : Plane →L[ℝ] ℝ)
    (hr : r ∈ (supportSet μ ((μ.1 u)⁻¹ • u)).extremePoints ℝ) :
    ∃ (v : ℕ → Plane) (s : ℕ → Plane →L[ℝ] ℝ), (∀ n, IsSmoothDirection μ (v n)) ∧
      (∀ n, supportSet μ ((μ.1 (v n))⁻¹ • v n) = {s n}) ∧ Tendsto v atTop (𝓝 u) ∧
      Tendsto s atTop (𝓝 r) := by
  obtain ⟨hu1, -⟩ := hu
  have hsupp : AhlbergHoffman.Convex.IsSupportAt μ.1 r u :=
    smoothApprox_support_facts μ hu1 (mem_extremePoints.1 hr).1
  have hconv : ConvexOn ℝ univ
      (fun s : ℝ => μ.1 (u + s • AhlbergHoffman.Convex.rot u)) :=
    AhlbergHoffman.Convex.convexOn_section μ.1 u
  have hcont : Continuous (fun s : ℝ => μ.1 (u + s • AhlbergHoffman.Convex.rot u)) :=
    (AhlbergHoffman.Convex.continuous_seminorm μ.1).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  rcases smoothApprox_endpoint_cases μ hu1 hr with h | h
  · obtain ⟨t, -, ht0, htd, htl⟩ := smoothApprox_exists_diffSeq_right hconv hcont
    exact smoothApprox_main μ hu1 hsupp t ht0 htd (h ▸ htl)
  · obtain ⟨t, -, ht0, htd, htl⟩ := smoothApprox_exists_diffSeq_left hconv hcont
    exact smoothApprox_main μ hu1 hsupp t ht0 htd (h ▸ htl)

end AhlbergHoffman.A2.Prescribed
