/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.FaceExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.SmoothTerminals
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.MonotoneLimitFamily
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.EndpointLimitAux

/-!
# The family at a corner endpoint, with its deterministic terminals
Part III, Section 4.3 (subsec:means: a covariant coalescing family at each endpoint of I, reached in prefixes along the deterministic terminal list "at all sites").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The family at a corner endpoint, with its deterministic terminals** (Part III, Section 4.3). For a
corner direction `u` and an endpoint `r` of the segment `I_{u/μ(u)}` there are a canonical family `G` of slope `r` and a
deterministic sequence `ζ` of terminals tending to `{u}` such that, almost surely, at every root and for every depth `m`,
the geodesics to `ζ n` are eventually longer than `m` and begin with the first `m` steps of `G ω x`. -/
theorem exists_endpoint_limit_family (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane)
    (hu : IsCornerDirection μ u) (r : Plane →L[ℝ] ℝ)
    (hr : r ∈ (supportSet μ ((μ.1 u)⁻¹ • u)).extremePoints ℝ) :
    ∃ (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ζ : ℕ → ℤ × ℤ), IsCanonicalFamily P G r ∧
      Tendsto ζ atTop (terminalFilter {u}) ∧ ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ n in atTop,
        ∃ p : grid.Walk x (ζ n), IsGeodesic ω p ∧ m < p.length ∧ ∀ l ≤ m, p.getVert l = G ω x l := by
  obtain ⟨v, s, hvs, hsv, hvu, hlim, hmono⟩ := endpointLimit_exists_sequence μ u hu r hr
  have hrE : r ∈ extremeSlopes μ := extremePoints_supportSet_subset μ _ hu.2.1 hr
  have hsE : ∀ n, s n ∈ extremeSlopes μ := fun n =>
    endpointLimit_mem_extremeSlopes_of_smooth (hvs n) (hsv n)
  choose Gs z hGs hzt hz using fun n =>
    exists_deterministic_terminals_of_smooth P hP μ hμ (v n) (s n) (hvs n) (hsv n)
  have hrep : ∀ n m : ℕ, s n = s m → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Gs n ω x = Gs m ω x :=
    fun n m h => endpointLimit_families_agree P hP μ hμ (hvs n) (hsv n) (hvs m)
      (by rw [hsv m, h]) (hzt n) (hzt m) (hz n) (hz m)
  obtain ⟨G, ζ, hG, hζ, hae⟩ := exists_coalescingFamily_of_monotone_slopes P hP μ hμ s r hsE hrE
    hmono hlim Gs hGs hrep z (fun n => endpointLimitSet (v n) n)
    (fun n => endpointLimit_escape (v n) n) (fun n => endpointLimit_eventually_mem (hzt n) n) hz
  exact ⟨G, ζ, hG, endpointLimit_tendsto_terminalFilter hvu hζ, hae.mono fun ω h => h.1⟩

end AhlbergHoffman.A2.Prescribed
