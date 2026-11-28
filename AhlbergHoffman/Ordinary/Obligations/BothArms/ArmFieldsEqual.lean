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
public import AhlbergHoffman.Ordinary.Core.Completion
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Ordinary.Obligations.BothArms.ArmFieldsEqualAuxMain

/-!
# Lines of the same positive slope have the same forward arm field

Source: Part I, Section 11 (two independent full-plane environments; Fubini gives a measurable full set of physical samples for which almost every pair of fillings passes these tests; one such pair suffices there for the pathwise conclusions).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Lines of the same positive slope have the same forward arm field** (Part I, Section 11). Under A1, almost
surely any two injective bigeodesics whose forward arms are Busemann-linear to the same supporting form `f` with
positive second coefficient have the same forward Busemann function. -/
theorem ae_busemann_eq_of_forward_slope_pos (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ p q : ℤ → ℤ × ℤ, Function.Injective p → IsBigeodesic ω p → Function.Injective q →
      IsBigeodesic ω q → ∀ f : Plane →L[ℝ] ℝ, IsSupporting μ f → 0 < f (!₂[0, 1]) →
        BusemannLinearTo ω (fun j : ℕ => p j) f → BusemannLinearTo ω (fun j : ℕ => q j) f →
          ∀ B C : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (fun j : ℕ => p j) B → IsBusemann ω (fun j : ℕ => q j) C →
            B = C := by
  exact ArmFieldsEqualAux.ae_busemann_eq P hP μ hμ

end AhlbergHoffman.Ordinary
