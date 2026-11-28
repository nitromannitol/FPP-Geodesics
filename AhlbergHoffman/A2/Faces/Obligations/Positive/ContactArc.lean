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
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Faces.Obligations.Positive.ContactArcAux

/-!
# The contact arc is an arc in an open half plane
Part II, Section 5.3 (prop:positive-area.b#directions-in-Sr: S_r, the arc of directions of the contact face F_r, of width less than pi).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The contact arc is an arc in an open half plane** (Part II, Section 5.3). For a supporting form `r`
of the norm `μ`, the contact arc `{u : |u| = 1, μ u = r u}` is connected and lies in the open half plane `{⟨u, w⟩ ≥ δ}` of
some unit vector `w`, with `δ > 0`. -/
theorem isConnected_contactArc_of_isSupporting (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ)
    (hr : IsSupporting μ r) :
    IsConnected (contactArc μ r) ∧
      ∃ (w : Plane) (δ : ℝ), ‖w‖ = 1 ∧ 0 < δ ∧ ∀ u ∈ contactArc μ r, δ ≤ inner ℝ u w := by
  exact ⟨AhlbergHoffman.A2.Prescribed.contactArcAux_isConnected hr,
    AhlbergHoffman.A2.Prescribed.contactArcAux_exists_halfplane hr⟩

end AhlbergHoffman.A2.Faces
