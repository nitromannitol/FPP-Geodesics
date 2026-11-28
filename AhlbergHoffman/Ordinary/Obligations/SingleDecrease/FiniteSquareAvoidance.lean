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
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.FiniteSquareAvoidanceAuxMain

/-!
# Finite-square avoidance

Source: Part I, Section 9 (first step of (9.3a): every fixed finite square is eventually missed by every Geo(b, z), z → S_f).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Finite-square avoidance** (Part I, Section 9). Under A1, for each deterministic supporting form `f`, almost
surely, for every finite set `S` of sites, for all `b` outside a finite set and all sufficiently late terminals
`z → S_f`, no geodesic walk from `b` to `z` visits `S`. -/
theorem ae_eventually_notMem_support (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) :
    ∀ᵐ ω ∂P, ∀ S : Finset (ℤ × ℤ), ∀ᶠ bz in cofinite ×ˢ toContact (contactArc μ f),
      ∀ p : grid.Walk bz.1 bz.2, IsGeodesic ω p → ∀ w ∈ S, w ∉ p.support := by
  exact FiniteSquareAvoidanceAux.ae_notMem_support P hP μ hμ f hf

end AhlbergHoffman.Ordinary
