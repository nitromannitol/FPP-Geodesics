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
import AhlbergHoffman.Ordinary.Obligations.Contact.Confinement
import AhlbergHoffman.Ordinary.Obligations.Contact.FarSiteAuxGeometry

/-!
# A far site on the row (8.0)

Source: Part I, Section 8 ("for every two sites `a, b` on the same row a site `c` sufficiently far to their right has both spacings large enough by (8.0)").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **A far site on the row (8.0)** (Part I, Section 8). Under the broader law, almost surely the following holds for every
compact set `U` of unit vectors in the open upper half-plane containing the contact of the derivative of `μ` at each
of its points: for any two sites `a`, `b` on one row there is a site `c` on the row to the right of both, and bounds
`Ha`, `Hb`, `Hc` on the offsets at `a`, `b`, `c` (for all late terminals `z → U`, simple geodesics from the site stay
within that distance of it on or below its row) such that twice the offset at `a`, `b` and twice that at `c` are less
than the distances from `a` and from `b` to `c`. -/
theorem ae_exists_farSite (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ U : Set Plane, IsCompact U → (∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1) →
      (∀ u ∈ U, ∀ f : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) f u → contactArc μ f ⊆ U) →
      ∀ a b : ℤ × ℤ, a.2 = b.2 → ∃ c : ℤ × ℤ, c.2 = a.2 ∧ a.1 < c.1 ∧ b.1 < c.1 ∧
        ∃ Ha Hb Hc : ℕ, 2 * (Ha : ℤ) < c.1 - a.1 ∧ 2 * (Hc : ℤ) < c.1 - a.1 ∧
          2 * (Hb : ℤ) < c.1 - b.1 ∧ 2 * (Hc : ℤ) < c.1 - b.1 ∧
          (∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
            ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ Ha) ∧
          (∀ᶠ z in toContact U, ∀ p : grid.Walk b z, p.IsPath → IsGeodesic ω p →
            ∀ w ∈ p.support, w.2 ≤ b.2 → ‖toPlane (w - b)‖ ≤ Hb) ∧
          (∀ᶠ z in toContact U, ∀ p : grid.Walk c z, p.IsPath → IsGeodesic ω p →
            ∀ w ∈ p.support, w.2 ≤ c.2 → ‖toPlane (w - c)‖ ≤ Hc) := by
  filter_upwards [ae_confinement P hP μ hμ] with ω hω U hUc hU1 hUcl a b _
  exact FarSiteAux.farSite_of_confinement (hω U hUc hU1 hUcl) a b

end AhlbergHoffman.Ordinary
