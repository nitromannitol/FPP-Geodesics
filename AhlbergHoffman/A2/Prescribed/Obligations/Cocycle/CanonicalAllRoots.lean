/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Core.Arrows

/-!
# Canonical families are linear at every root
Part II, Section 2 (coalescing rays have the same Busemann function).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Canonical families are linear at every root** (Part II, Section 2). If `G` is canonical of
slope `r`, then almost surely the Busemann function of the ray of `G` from every root is linear to `r`. -/
theorem isCanonicalFamily_busemannLinearTo (P : Measure Config) [IsProbabilityMeasure P]
    (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Plane →L[ℝ] ℝ) (hG : IsCanonicalFamily P G r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, BusemannLinearTo ω (G ω x) r := by
  filter_upwards [hG.1.2.2.2, hG.2] with ω hc hB x
  obtain ⟨B, hBus, hlin⟩ := hB
  obtain ⟨i, j, hij⟩ := hc 0 x
  refine ⟨B, fun u v => ?_, hlin⟩
  have h1 := (hBus u v).comp (tendsto_add_atTop_nat i)
  rw [← tendsto_add_atTop_iff_nat j]
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply, add_comm _ i, add_comm _ j, hij n]

end AhlbergHoffman.A2.Prescribed
