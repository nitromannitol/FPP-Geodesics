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
import AhlbergHoffman.Ordinary.Main.Differentiability
import AhlbergHoffman.Ordinary.Obligations.Differences.NearlyMinimizingDirections
import AhlbergHoffman.Ordinary.Obligations.Contact.ConfinementAuxGeometry

/-!
# Confinement (8.0)

Source: Part I, Section 8 ((8.0): uniform lower excursions of simple minimizers to a compact union of contacts in the upper half-plane).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Confinement (8.0)** (Part I, Section 8). Under the broader law, almost surely the following holds for every
compact set `U` of unit vectors in the open upper half-plane that contains the contact of the derivative of `μ` at
each of its points: for every `A` and `ε > 0`, for all large `R` and every site `a` with `|a| ≤ A R`, for all
sufficiently late terminals `z → U`, every simple minimizer from `a` to `z` stays within distance `ε R` of `a` at
each of its vertices on or below the row of `a`. -/
theorem ae_confinement (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ U : Set Plane, IsCompact U → (∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1) →
      (∀ u ∈ U, ∀ f : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) f u → contactArc μ f ⊆ U) →
      ∀ A ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ A * R →
        ∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
          ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ ε * R := by
  filter_upwards [ae_mem_contactArc_of_passExcess P hP μ hμ] with ω h75 U hUc hU1 hUcl A ε hε
  exact ConfinementAux.confinement_of_pathwise μ ω (Main.differentiableAt_of_broaderLaw P hP μ hμ) h75 U hUc hU1
    hUcl A ε hε

end AhlbergHoffman.Ordinary
