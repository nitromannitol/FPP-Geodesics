/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Bigeo.Part2.ForkCountAux
public import AhlbergHoffman.Infra.Shape.Lattice
public import AhlbergHoffman.Ordinary.Obligations.BothArms.BranchSitesInTreeAuxGeometry

/-!
# At most as many branching sites as endpoints, minus one

Source: Part I, Section 10 (the union of the finite geodesics from a to the retained vertices is a finite tree; at most as many branching vertices as retained endpoints).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **At most as many branching sites as endpoints, minus one** (Part I, Section 10). Assume unique finite geodesics. For a
site `a` and a finite set `S` of endpoints, the set of sites `x` at which two geodesic walks from `a` to points of `S`
pass through `x` at the same index and leave it by different steps has at most `|S| - 1` elements. -/
theorem encard_branchSites_le (ω : Config) (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (a : ℤ × ℤ) (S : Finset (ℤ × ℤ)) :
    {x : ℤ × ℤ | ∃ b₁ ∈ S, ∃ b₂ ∈ S, ∃ (p₁ : grid.Walk a b₁) (p₂ : grid.Walk a b₂),
      IsGeodesic ω p₁ ∧ IsGeodesic ω p₂ ∧ ∃ i : ℕ, i + 1 ≤ p₁.length ∧ i + 1 ≤ p₂.length ∧
        p₁.getVert i = x ∧ p₂.getVert i = x ∧ p₁.getVert (i + 1) ≠ p₂.getVert (i + 1)}.encard ≤
      ((S.card - 1 : ℕ) : ℕ∞) := by
  exact BranchSitesInTreeAux.encard_branchSites_le huniq a S

end AhlbergHoffman.Ordinary
