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
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.Smooth
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.SmoothTerminalsAux
public import AhlbergHoffman.R418.Exist.MeanLimit

/-!
# Deterministic terminals for a smooth direction
Part III, Section 4.2 ("for the smooth test the paths converge in prefixes on the whole filter at every start"), Part III, Section 4.3 (deterministic ordinary terminals from the smooth construction).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Deterministic terminals for a smooth direction** (Part III, Sections 4.2 and 4.3). Let `v` be a
smooth direction with unique supporting form `s`. Then there are a canonical family `G` of slope `s` and a deterministic
sequence `z` of terminals tending to `{v}` such that, almost surely, at every root `x` and for every depth `m`, the
geodesics from `x` to `z k` are eventually longer than `m` and begin with the first `m` steps of `G ω x`. -/
theorem exists_deterministic_terminals_of_smooth (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (v : Plane)
    (s : Plane →L[ℝ] ℝ) (hv : IsSmoothDirection μ v) (hs : supportSet μ ((μ.1 v)⁻¹ • v) = {s}) :
    ∃ (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (z : ℕ → ℤ × ℤ), IsCanonicalFamily P G s ∧
      Tendsto z atTop (terminalFilter {v}) ∧ ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop,
        ∃ p : grid.Walk x (z k), IsGeodesic ω p ∧ m < p.length ∧ ∀ l ≤ m, p.getVert l = G ω x l := by
  obtain ⟨G, hG, hae⟩ := exclusion_smooth P hP μ hμ {v} isCompact_singleton (singleton_nonempty v) s
    (fun u hu => by
      rw [mem_singleton_iff] at hu
      subst hu
      exact ⟨hv, hs⟩)
  choose z hz using fun k : ℕ => R418.Exist.exists_round_point ((k : ℝ) • v)
  have hzt : Tendsto z atTop (terminalFilter {v}) :=
    smoothTerminals_tendsto (mem_singleton v) hv.1 hz
  refine ⟨G, z, hG, hzt, ?_⟩
  filter_upwards [ae_isMetricConfig P hP, hae] with ω hω hω' x m
  exact smoothTerminals_eventually_geodesic_prefix hω hzt (subset_of_eq (hω'.1 x)) m

end AhlbergHoffman.A2.Prescribed
