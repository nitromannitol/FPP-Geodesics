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
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.Corner
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.CanonicalAllRoots
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.SmoothLinear
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.CornersCountable
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.LinearExtremeAux

/-!
# All-ray linearity
Part III, Sections 4.3 and 5.1 (All-ray linearity; every realized slope is extreme).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **All-ray linearity** (Part III, Section 4.3, AH 2.5) together with Part III, Section 5.1 (every realized slope
is extreme). Almost surely, every ray `g` from every root has a linear Busemann asymptote `ρ` which is an extreme
point of the dual ball, and every direction of `g` lies in the contact arc of `ρ`. -/
theorem ae_rays_busemannLinear_extreme (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ y : ℤ × ℤ, ∀ g ∈ rays ω y, ∃ ρ ∈ extremeSlopes μ,
      BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ := by
  have hC : {u : Plane | IsCornerDirection μ u}.Countable := countable_setOf_isCornerDirection μ
  have : Countable {u : Plane | IsCornerDirection μ u} := hC.to_subtype
  choose r₁ r₂ G₁ G₂ hspec using fun u : {u : Plane | IsCornerDirection μ u} =>
    exclusion_corner P hP μ hμ u.1 u.2
  have hcorner : ∀ᵐ ω ∂P, ∀ u : {u : Plane | IsCornerDirection μ u},
      (∀ x : ℤ × ℤ, prefixLimitSet ω x {u.1} = {G₁ u ω x, G₂ u ω x}) ∧
        (∀ x : ℤ × ℤ, BusemannLinearTo ω (G₁ u ω x) (r₁ u)) ∧
        ∀ x : ℤ × ℤ, BusemannLinearTo ω (G₂ u ω x) (r₂ u) := by
    rw [ae_all_iff]
    intro u
    obtain ⟨-, -, h1, h2, hae⟩ := hspec u
    filter_upwards [hae, isCanonicalFamily_busemannLinearTo P (G₁ u) (r₁ u) h1,
      isCanonicalFamily_busemannLinearTo P (G₂ u) (r₂ u) h2] with ω hω hl₁ hl₂
    exact ⟨hω.1, hl₁, hl₂⟩
  filter_upwards [A2.ae_isShapeConfig P hP hμ, ae_busemannLinearTo_of_smooth_dir P hP μ hμ, hcorner]
    with ω hS hSm hCo
  refine linearExtreme_of_events hS hSm fun u hu => ?_
  obtain ⟨-, hext, -⟩ := hspec ⟨u, hu⟩
  obtain ⟨hD, hl₁, hl₂⟩ := hCo ⟨u, hu⟩
  exact ⟨r₁ ⟨u, hu⟩, r₂ ⟨u, hu⟩, G₁ ⟨u, hu⟩ ω, G₂ ⟨u, hu⟩ ω, hext, hD, hl₁, hl₂⟩

end AhlbergHoffman.A2.Prescribed
