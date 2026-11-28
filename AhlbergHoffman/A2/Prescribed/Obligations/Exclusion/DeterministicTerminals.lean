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
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.TangentClosure
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.SmoothTerminals
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.EndpointLimit
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.DeterministicTerminalsAux

/-!
# Every extreme slope has a canonical family with a deterministic sequence of terminals
Part III, Sections 5.1 and 5.2 ("such approximations are available from the smooth construction and, for nonexposed extreme slopes, the corner-endpoint terminal lists").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Every extreme slope has a canonical family with a deterministic sequence of terminals** (Part III, Sections 5.1 and 5.2). For every extreme point `r` of the dual ball there are a canonical family `G` of
slope `r` and a deterministic sequence of escaping terminals `z` such that, almost surely, at every root and depth `m`
the geodesics to `z k` are eventually longer than `m` and begin with the first `m` steps of `G ω x`. -/
theorem exists_deterministic_terminals_of_extreme (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (r : Plane →L[ℝ] ℝ)
    (hr : r ∈ extremeSlopes μ) :
    ∃ (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (z : ℕ → ℤ × ℤ), IsCanonicalFamily P G r ∧
      Tendsto (fun k => max |(z k).1| |(z k).2|) atTop atTop ∧ ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (m : ℕ),
        ∀ᶠ k in atTop, ∃ p : grid.Walk x (z k), IsGeodesic ω p ∧ m < p.length ∧
          ∀ l ≤ m, p.getVert l = G ω x l := by
  rcases (mem_extremeSlopes_iff μ r).1 hr with hT | ⟨u, hu, hru⟩
  · obtain ⟨u, hu, hsupp⟩ := detApprox_tangent_direction μ hT
    obtain ⟨G, z, hG, hzt, hae⟩ := exists_deterministic_terminals_of_smooth P hP μ hμ u r hu hsupp
    exact ⟨G, z, hG, detApprox_tendsto_max hzt, hae⟩
  · obtain ⟨G, ζ, hG, hζ, hae⟩ := exists_endpoint_limit_family P hP μ hμ u hu r hru
    exact ⟨G, ζ, hG, detApprox_tendsto_max hζ, hae⟩

end AhlbergHoffman.A2.Prescribed
