/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.LineWinding
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.Infra.Planar.Cocycle
public import AhlbergHoffman.A2.Faces.Obligations.Positive.LineWindingAuxLimit

/-!
# A winding function for the line of two rays
Part II, Section 5.3 (prop:positive-area#side-V, #face-sum: faces with interiors in V; Jordan separation); Part IV, Section 4.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **A winding function for the line of two rays** (Part II, Section 5.3). For two distinct geodesic
rays `Rm, Rp` from a common root on a metric configuration, the line through `Rm` (backwards) and `Rp` has a winding
function `W` on the unit faces: it satisfies the jump relations with the net traversal numbers of the line, takes
two values `v` and `v - 1`, and all four faces at a vertex off the line have the value `v` if the vertex is on the left of
the line and `v - 1` if it is on the right. -/
theorem exists_windingPair_lineOfRays (ω : Config) (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp) :
    ∃ (W : ℤ × ℤ → ℤ) (v : ℤ),
      Planar.IsWindingPair W (Planar.lineNet (Planar.lineOfRays Rm Rp)) ∧
      (∀ c, W c = v ∨ W c = v - 1) ∧
      ∀ w : ℤ × ℤ, w ∉ Set.range (Planar.lineOfRays Rm Rp) → ∀ i : Fin 4,
        (Planar.IsLeftOf (Planar.lineOfRays Rm Rp) w → W (Planar.face w i) = v) ∧
        (Planar.IsRightOf (Planar.lineOfRays Rm Rp) w → W (Planar.face w i) = v - 1) := by
  obtain ⟨F, N, hP, hF, hN, hzero⟩ := lineWinding_approximants hω hRm hRp hne
  obtain ⟨W, hW, hvals, hleft⟩ := lineWinding_limit hP hF hN hzero
  have hℓ : Planar.IsLine Planar.squareLattice (Planar.lineOfRays Rm Rp) :=
    Planar.isLine_lineOfRays (Glue.isRay_planar hω.1 hRm.2) (Glue.isRay_planar hω.1 hRp.2)
      (hRm.1.trans hRp.1.symm) (Glue.treeLike_of_mem_rays hω.2.2 hRm hRp) hne
  refine ⟨W, 0, hW, ?_, ?_⟩
  · simpa using hvals
  · intro w hw i
    simpa using lineWinding_sides hℓ hW hleft w hw i

end AhlbergHoffman.A2.Faces
