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
import AhlbergHoffman.Ordinary.Obligations.Contact.StrictDifferencePersists
import AhlbergHoffman.Ordinary.Obligations.Contact.FarSite
import AhlbergHoffman.Ordinary.Obligations.Contact.ContactLimitOrder
import AhlbergHoffman.Ordinary.Obligations.Contact.ExceptionalCoefficientListAuxGeometry

/-!
# The list of exceptional coefficients (8.5)

Source: Part I, Section 8 ((8.5): the list `sup{s ∈ D : u_ab(s) < v}` records every coefficient of positive width).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The list of exceptional coefficients (8.5)** (Part I, Section 8). Under the broader law, almost surely the
following holds. Let `U` be a compact set of unit vectors in the open upper half-plane containing the contact of the
derivative of `μ` at each of its points, `φ` a family of supporting forms with `φ s e₁ = s`, `φ s e₂ > 0` and contact
in `U`, for `s` in a set `I` of coefficients, the contacts being ordered from left to right as `s` increases, and `D`
a countable subset of `I`. If at `r ∈ I`, which is a limit from below of points of `D`, the ordinary differences do not
converge at some pair (positive width), then there are two sites `a`, `b` on one row, `a` to the left of `b`, and a
rational `v` such that the supremum of the coefficients `s ∈ D` with `u_ab(s) < v` is exactly `r`, where `u_ab(s)` is
the limsup of `T(a, z) - T(b, z)` along `z →` the contact of `φ s`. -/
theorem ae_exists_entry_eq_of_pos_width (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ U : Set Plane, IsCompact U → (∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1) →
      (∀ u ∈ U, ∀ f : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) f u → contactArc μ f ⊆ U) →
      ∀ (φ : ℝ → Plane →L[ℝ] ℝ) (I D : Set ℝ), D.Countable → D ⊆ I →
        (∀ s ∈ I, IsSupporting μ (φ s) ∧ φ s (!₂[1, 0]) = s ∧ 0 < φ s (!₂[0, 1]) ∧
          contactArc μ (φ s) ⊆ U) →
        (∀ s ∈ I, ∀ t ∈ I, s < t →
          ∀ u ∈ contactArc μ (φ s), ∀ v ∈ contactArc μ (φ t), u 0 * v 1 < v 0 * u 1) →
        ∀ r ∈ I, (∀ η : ℝ, 0 < η → ∃ s ∈ D, r - η < s ∧ s < r) →
          (∃ x y : ℤ × ℤ,
            Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z)
                (toContact (contactArc μ (φ r))) ≠
              Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z)
                (toContact (contactArc μ (φ r)))) →
          ∃ a b : ℤ × ℤ, a.2 = b.2 ∧ a.1 < b.1 ∧ ∃ v : ℚ,
            (⨆ s ∈ D, if Filter.limsup (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω b z)
                (toContact (contactArc μ (φ s))) < (v : ℝ) then (s : EReal) else ⊥) = (r : EReal) := by
  filter_upwards [ae_exists_rowPair_ne_of_contactLimit_ne P hP μ hμ, ae_exists_farSite P hP μ hμ,
    ae_contactLimit_le_of_separated P hP μ hμ] with ω hpers hfar hord
  intro U hUc hU1 hUder φ I D _ hDI hφ hφord r hr hacc hpos
  exact ExceptionalCoefficientListAux.exists_entry_eq hU1 hpers (hfar U hUc hU1 hUder) (hord U hUc hU1) hDI
    (fun s hs => ⟨(hφ s hs).1, (hφ s hs).2.2.2⟩) hφord hr hacc hpos

end AhlbergHoffman.Ordinary
