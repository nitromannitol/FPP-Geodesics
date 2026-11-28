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
public import AhlbergHoffman.Ordinary.Obligations.Differences.DifferenceLimsup
public import AhlbergHoffman.Ordinary.Obligations.Differences.DifferenceExistsBoundAuxLimsup

/-!
# Finiteness of `C⁺_ε` at the origin

Source: Part I, Section 7 (C⁺_ε(0) = sup_{b,z} (E_z(0,b) - ε|b|)₊ is finite almost surely; bounded displacements cause no problem since |E_z(a,b)| ≤ T(a,b) + μ(b - a)).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Finiteness of `C⁺_ε` at the origin** (Part I, Section 7). Under the broader law, almost surely for every `ε > 0`
there is a finite `K` with `T(0,z) - T(b,z) - μ(z) + μ(z - b) ≤ ε |b| + K` for all sites `b, z`. -/
theorem ae_exists_difference_le (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ b z : ℤ × ℤ,
      (passageTime ω 0 z : ℝ) - passageTime ω b z - μ.1 (toPlane z) + μ.1 (toPlane (z - b)) ≤
        ε * ‖toPlane b‖ + K := by
  filter_upwards [ae_eventually_difference_le P hP μ hμ] with ω hω
  exact DifferenceExistsBoundAux.exists_le_mul_add
    (N := fun b : ℤ × ℤ => ‖toPlane b‖)
    (E := fun b z => (passageTime ω 0 z : ℝ) - passageTime ω b z - μ.1 (toPlane z) +
      μ.1 (toPlane (z - b)))
    (M := fun b => passageTime ω 0 b + μ.1 (toPlane b))
    (fun b z => DifferenceExistsBoundAux.difference_le_passageTime_add μ ω b z)
    DifferenceExistsBoundAux.finite_norm_toPlane_le (fun b => norm_nonneg _) hω

end AhlbergHoffman.Ordinary
