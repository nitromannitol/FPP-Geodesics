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
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.LinearExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.CornersCountable
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.RealizeTangent
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.Corner
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.CanonicalAllRoots
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.BusemannLinearUnique
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.TangentClosure

/-!
# Simultaneous realization
Part III, Section 5.1 (subsec:probe, simultaneous realization C_x = D = E_*).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Simultaneous realization** (Part III, Section 5.1). Almost surely, at every root `x`, the
set of linear asymptotes of Busemann functions of rays from `x` is exactly the set `E_*` of extreme points of the
dual ball. -/
theorem ae_realized_eq_extremeSlopes (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} = extremeSlopes μ := by
  have hC : {u : Plane | IsCornerDirection μ u}.Countable := countable_setOf_isCornerDirection μ
  have : Countable {u : Plane | IsCornerDirection μ u} := hC.to_subtype
  choose r₁ r₂ G₁ G₂ hspec using fun u : {u : Plane | IsCornerDirection μ u} =>
    exclusion_corner P hP μ hμ u.1 u.2
  have hcorner : ∀ᵐ ω ∂P, ∀ u : {u : Plane | IsCornerDirection μ u},
      (∀ x : ℤ × ℤ, G₁ u ω x ∈ rays ω x ∧ BusemannLinearTo ω (G₁ u ω x) (r₁ u)) ∧
        ∀ x : ℤ × ℤ, G₂ u ω x ∈ rays ω x ∧ BusemannLinearTo ω (G₂ u ω x) (r₂ u) := by
    rw [ae_all_iff]
    intro u
    obtain ⟨-, -, h1, h2, -⟩ := hspec u
    filter_upwards [h1.1.2.1, h2.1.2.1, isCanonicalFamily_busemannLinearTo P (G₁ u) (r₁ u) h1,
      isCanonicalFamily_busemannLinearTo P (G₂ u) (r₂ u) h2] with ω ha hb hc hd
    exact ⟨fun x => ⟨ha x, hc x⟩, fun x => ⟨hb x, hd x⟩⟩
  filter_upwards [ae_exists_ray_busemannLinearTo_of_isTangent P hP μ hμ,
    ae_rays_busemannLinear_extreme P hP μ hμ, hcorner] with ω hT hext hCo x
  ext r
  constructor
  · rintro ⟨g, hg, hl⟩
    obtain ⟨ρ, hρ, hl', -⟩ := hext x g hg
    rw [busemannLinearTo_unique ω g r ρ hl hl']
    exact hρ
  · intro hr
    rcases (mem_extremeSlopes_iff μ r).1 hr with ht | ⟨u, hu, hru⟩
    · exact hT x r ht
    · obtain ⟨-, hext', -, -, -⟩ := hspec ⟨u, hu⟩
      rw [hext'] at hru
      obtain ⟨h1, h2⟩ := hCo ⟨u, hu⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hru
      rcases hru with h | h
      · subst h
        exact ⟨G₁ ⟨u, hu⟩ ω x, (h1 x).1, (h1 x).2⟩
      · subst h
        exact ⟨G₂ ⟨u, hu⟩ ω x, (h2 x).1, (h2 x).2⟩

end AhlbergHoffman.A2.Prescribed
