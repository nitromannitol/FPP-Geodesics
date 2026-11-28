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
public import AhlbergHoffman.R418.Metric.Unique
public import AhlbergHoffman.Bridge.Law
public import AhlbergHoffman.Infra.RayGlue

/-!
# Positivity and unique finite geodesics

Source: Part I, Sections 2 and 9 (positivity, existence by finite balls and loop erasure, simultaneous uniqueness).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Positivity and unique finite geodesics** (Part I, Sections 2 and 9). Under A1, almost surely all weights are
positive and any two sites are joined by exactly one geodesic walk. -/
theorem ae_forall_pos_and_existsUnique_isGeodesic (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) :
    ∀ᵐ ω ∂P, (∀ e, 0 < ω e) ∧ ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p := by
  obtain ⟨F, hFprob, hIID, hF0, -⟩ := hP
  -- finite passage-time balls: a simple geodesic exists between any two sites (Kesten's estimate)
  have hlt := Bridge.singleton_lt_bondCriticalProb_of_forall_eq_zero F hF0
  filter_upwards [R418.ae_forall_pos F hF0 P hIID, Bridge.ae_exists_isPath_isGeodesic F hlt P hIID,
    R418.ae_forall_walkCost_ne F hF0 P hIID] with ω hpos hex hne
  refine ⟨hpos, fun u v => ?_⟩
  obtain ⟨γ, hγ, hgγ⟩ := hex u v
  refine ⟨γ, hgγ, fun p hp => ?_⟩
  by_contra hpγ
  -- with positive weights every geodesic walk is a path; two distinct paths never tie
  have hpp := Glue.isPath_of_isGeodesic hpos hp
  exact hne u v p γ hpp hγ hpγ (hp.trans hgγ.symm)

end AhlbergHoffman.Ordinary
