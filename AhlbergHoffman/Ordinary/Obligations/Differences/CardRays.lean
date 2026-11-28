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
public import Mathlib.SetTheory.Cardinal.Continuum
import AhlbergHoffman.Infra.Shape.Theorem
import AhlbergHoffman.Ordinary.Obligations.Differences.CardRaysAuxGeometry
import AhlbergHoffman.Ordinary.Obligations.Differences.Realization

/-!
# Continuum many rays at every root

Source: Part I, Section 7 (2.4: continuum many rays at every root).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Continuum many rays at every root** (Part I, Section 7.4). Under A1, almost surely every root has exactly
continuum many rays. -/
theorem ae_card_rays_eq_continuum (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = Cardinal.continuum := by
  -- a shape norm `μ` exists under A1, and a continuum of distinct supporting forms `σ t`
  obtain ⟨μ, hμ⟩ := Shape.exists_isShapeNorm P hP
  obtain ⟨σ, hσ, hσinj⟩ := CardRaysAux.exists_injective_isSupporting μ
  -- almost surely every supporting form is the Busemann slope of a ray from every root
  filter_upwards [ae_exists_injective_ray_busemannLinearTo P hP.broaderLaw μ hμ] with ω hω x
  refine le_antisymm (CardRaysAux.mk_rays_le ω x) (CardRaysAux.continuum_le_mk_rays hσinj fun t => ?_)
  obtain ⟨g, hg, -, hlin, -⟩ := hω x (σ t) (hσ t)
  exact ⟨g, hg, hlin⟩

end AhlbergHoffman.Ordinary
