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
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import AhlbergHoffman.Ordinary.Main.Differentiability
import AhlbergHoffman.Ordinary.Obligations.Inputs.UniqueGeodesics
import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinear
import AhlbergHoffman.Ordinary.Obligations.Differences.NearlyMinimizingDirections
import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.AeBusemannLinearToOfPrefixLimitAuxMain

/-!
# Prefix limits of geodesics to `S_f` have slope `f`

Source: Part I, Section 9 (the vertices of a prefix limit tend to K by (7.5); by §7 its slope is f).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Prefix limits of geodesics to `S_f` have slope `f`** (Part I, Section 9). Under A1, for each deterministic supporting
form `f`, almost surely every injective ray `g` from any root `x` such that, for every depth `i`, all geodesic walks
from `x` to late terminals `z → S_f` begin with the first `i` steps of `g`, has a Busemann function asymptotically linear
to `f`. -/
theorem ae_busemannLinearTo_of_prefix_limit (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) :
    ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays ω x → Function.Injective g →
      (∀ i : ℕ, ∀ᶠ z in toContact (contactArc μ f), ∀ p : grid.Walk x z, IsGeodesic ω p →
        ∀ j : ℕ, j ≤ i → p.getVert j = g j) → BusemannLinearTo ω g f := by
  filter_upwards [ae_forall_pos_and_existsUnique_isGeodesic P hP,
    ae_busemannLinearTo_of_injective_ray P hP.broaderLaw μ hμ,
    ae_mem_contactArc_of_passExcess P hP.broaderLaw μ hμ] with ω hex hlin hdir x g hg hinj hpre
  exact AeBusemannLinearToOfPrefixLimitAux.busemannLinearTo_of_prefix μ
    (Main.differentiableAt_of_broaderLaw P hP.broaderLaw μ hμ) f hf ω hex.2 hlin hdir x g hg hinj hpre

end AhlbergHoffman.Ordinary
