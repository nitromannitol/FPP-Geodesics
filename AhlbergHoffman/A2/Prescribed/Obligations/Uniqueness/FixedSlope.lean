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
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.CanonicalAllRoots
public import AhlbergHoffman.A2.Prescribed.Obligations.Uniqueness.FaceFamily
public import AhlbergHoffman.A2.Prescribed.Obligations.Uniqueness.FixedSlopeAuxCases

/-!
# Uniqueness for a fixed extreme slope
Part III, Section 5.2 (prescribed-slope uniqueness).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Uniqueness for a fixed extreme slope** (Part III, Section 5.2, Ahlberg and Hoffman 2.6, second sentence). For
an extreme point `r` of the dual ball and any canonical family `G` of slope `r`, almost surely every ray at every
root whose Busemann function is linear to `r` is the ray of `G` from that root. -/
theorem fixed_slope_uniqueness_extreme (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (r : Plane →L[ℝ] ℝ)
    (hr : r ∈ extremeSlopes μ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hG : IsCanonicalFamily P G r) :
    ∀ᵐ ω ∂P, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, BusemannLinearTo ω g r → g = G ω v := by
  have huniq : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ g' ∈ rays ω x,
      BusemannLinearTo ω g r → BusemannLinearTo ω g' r → g = g' := by
    rcases exists_smooth_cover_of_contact μ r hr with ⟨u₀, hcontact, hcorner⟩ |
      ⟨v, K, -, hvs, hK, hcov, hns⟩
    · exact fixedSlopeAux_unique_corner P hP μ hμ r u₀ hcorner hcontact
    · exact fixedSlopeAux_unique_smooth P hP μ hμ r v K hvs hK hcov hns
  filter_upwards [huniq, isCanonicalFamily_busemannLinearTo P G r hG, hG.1.2.1] with ω h1 h2 h3
  intro v g hg hlin
  exact h1 v g hg (G ω v) (h3 v) hlin (h2 v)

end AhlbergHoffman.A2.Prescribed
