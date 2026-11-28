-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Providers.SlopeSetSupports

/-!
# Theorem A (ii): supports in `D` and the complementary components

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) line 163: "The set
`D` contains every tangent functional of `∂B` and both endpoints of `I_p` at every `p ∈ ∂B`. Every
connected component `J = (a,b)` of `𝒮 \ D` is an open subinterval of `int I_{p_J}` for a corner
`p_J ∈ ∂B`." With line 122: `I_p := {r ∈ 𝒮 : r(p) = 1}`; `p` is a *corner* if `I_p` is a
nondegenerate arc; tangent functionals are the elements of singleton `I_p`. See
`docs/A2-SURFACE.md`.

`I_p` is the segment `{r ≤ μ, r(p) = 1}` of the dual space, so its endpoints are its extreme
points. Tangent functionals are the frozen A1 `IsTangent`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- **Theorem A (ii)** (A2-final 163). Under A2, `D` contains every tangent functional and both
endpoints of `I_p` for every `p ∈ ∂B`, and every component `J = (a, b)` of `𝒮 \ D` lies in the
interior of `I_{p_J}` for a corner `p_J ∈ ∂B`. -/
theorem slopeSet_supports_and_gaps (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    (∀ ρ : Plane →L[ℝ] ℝ, IsTangent μ ρ → ρ ∈ slopeSet P) ∧
    (∀ p : Plane, μ.1 p = 1 →
      {s : Plane →L[ℝ] ℝ | IsSupporting μ s ∧ s p = 1}.extremePoints ℝ ⊆ slopeSet P) ∧
    ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b → ∃ p : Plane, μ.1 p = 1 ∧
      {s : Plane →L[ℝ] ℝ | IsSupporting μ s ∧ s p = 1}.Nontrivial ∧
      ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b →
        r ∈ {s : Plane →L[ℝ] ℝ | IsSupporting μ s ∧ s p = 1} \
          {s : Plane →L[ℝ] ℝ | IsSupporting μ s ∧ s p = 1}.extremePoints ℝ :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.SlopeSetSupports.slopeSet_supports_and_gaps P hP μ hμ
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
