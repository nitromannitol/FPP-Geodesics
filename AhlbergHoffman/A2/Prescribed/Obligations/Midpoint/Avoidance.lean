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
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.Corner
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.SmoothOrCorner
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.AvoidanceBigeodesic
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.AvoidanceAux

/-!
# Exact avoidance
Part III, Section 4.4 (subsec:midpoint, exact avoidance of every fixed square).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Exact avoidance** (Part III, Section 4.4). For a fixed unit vector `u`, almost surely, for
every finite set `S` of sites there is `j` such that no geodesic from `x` to `z` with `|x|, |z| ≥ j` and the direction
of `z` within `1/(j+1)` of `u` visits `S`. -/
theorem ae_exact_avoidance (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane) (hu : ‖u‖ = 1) :
    ∀ᵐ ω ∂P, ∀ S : Finset (ℤ × ℤ), ∃ j : ℕ, ∀ x z : ℤ × ℤ, (j : ℝ) ≤ ‖toPlane x‖ →
      (j : ℝ) ≤ ‖toPlane z‖ → ‖unitDir z - u‖ < 1 / ((j : ℝ) + 1) →
        ∀ p : grid.Walk x z, IsGeodesic ω p → ∀ v ∈ S, v ∉ p.support := by
  -- one or two canonical families whose ends at every root contain `D_x({u})`, with finite ancestor sets
  obtain ⟨G₁, G₂, hG⟩ : ∃ G₁ G₂ : Config → ℤ × ℤ → ℕ → ℤ × ℤ, ∀ᵐ ω ∂P,
      (∀ y : ℤ × ℤ, prefixLimitSet ω y {u} ⊆ {G₁ ω y, G₂ ω y}) ∧
        (∀ y : ℤ × ℤ, (ancestors (G₁ ω) y).Finite) ∧ ∀ y : ℤ × ℤ, (ancestors (G₂ ω) y).Finite := by
    rcases isSmoothDirection_or_isCornerDirection μ u hu with hs | hc
    · obtain ⟨hnorm, hμu, r, hr⟩ := hs
      obtain ⟨G, -, hG⟩ := exclusion_smooth P hP μ hμ {u} isCompact_singleton (singleton_nonempty u) r
        (by
          intro v hv
          rw [Set.mem_singleton_iff] at hv
          subst hv
          exact ⟨⟨hnorm, hμu, r, hr⟩, hr⟩)
      refine ⟨G, G, ?_⟩
      filter_upwards [hG] with ω h
      refine ⟨fun y => ?_, h.2, h.2⟩
      rw [h.1 y]
      intro g hg
      exact Or.inl hg
    · obtain ⟨r₁, r₂, G₁, G₂, -, -, -, -, h⟩ := exclusion_corner P hP μ hμ u hc
      refine ⟨G₁, G₂, ?_⟩
      filter_upwards [h] with ω h
      exact ⟨fun y => (h.1 y).le, h.2.1, h.2.2⟩
  rw [ae_all_iff]
  intro S
  filter_upwards [ae_isMetricConfig P hP, hG] with ω hω hω'
  obtain ⟨hsub, hfin₁, hfin₂⟩ := hω'
  by_contra hcon
  push Not at hcon
  obtain ⟨γ, hγ, -, hγp⟩ := exists_bigeodesic_of_visits ω hω u hu S hcon
  refine avoidanceAux_false_of_suffix hω hγ (G₁ := G₁ ω) (G₂ := G₂ ω) (fun i => ?_) (hfin₁ _) (hfin₂ _)
  exact hsub _ (hγp i)

end AhlbergHoffman.A2.Prescribed
