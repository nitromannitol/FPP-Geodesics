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
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Ordinary.Obligations.Inputs.UniqueGeodesics

/-!
# Rays and bigeodesics are self-avoiding under A1

Source: Part I, Sections 1 and 9 (rays and bigeodesics are self-avoiding; positivity under A1).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Rays and bigeodesics are self-avoiding under A1** (Part I, Sections 1 and 9). Almost surely every ray and every
bigeodesic is injective (the frozen `IsRay`, `IsBigeodesic` do not require it). -/
theorem ae_injective_of_isRay_of_isBigeodesic (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) :
    ∀ᵐ ω ∂P, (∀ g : ℕ → ℤ × ℤ, IsRay ω g → Function.Injective g) ∧
      ∀ g : ℤ → ℤ × ℤ, IsBigeodesic ω g → Function.Injective g := by
  -- on the positivity event, every ray and bigeodesic is a planar (self-avoiding) ray, resp. line
  filter_upwards [ae_forall_pos_and_existsUnique_isGeodesic P hP] with ω hω
  exact ⟨fun g hg => (Glue.isRay_planar hω.1 hg).injective,
    fun g hg => (Glue.isLine_planar hω.1 hg).injective⟩

end AhlbergHoffman.Ordinary
