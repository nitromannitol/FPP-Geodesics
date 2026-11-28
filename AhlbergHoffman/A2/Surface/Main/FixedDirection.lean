-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Providers.FixedDirection

/-!
# Corollary 1.3: fixed differentiability directions (AH Theorem 2.2 under A2)

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) lines 191–194:
"Assume A2, and fix a deterministic unit vector `u ∈ S¹` such that `p = u/μ(u) ∈ ∂B` has a unique
supporting functional `r_u ∈ 𝒮`. Then on a full-probability event (which may depend on `u`), every
ray from any lattice root having `u` as an accumulation direction coalesces with `G_{r_u}`; in
particular, no two disjoint infinite geodesics have `u` as an accumulation direction, and no
bigeodesic has an arm accumulating at `u`." See `docs/A2-SURFACE.md`.

`G_{r_u}` presupposes `r_u ∈ D` (Theorem A (ii), used at line 834); the anchor states it. "An arm
accumulating at `u`" is `u ∈ biDir g` (accumulation as `|k| → ∞`), as in the frozen A1 `ah_2_2`.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2

/-- **Corollary 1.3** (A2-final 191–194; AH Theorem 2.2 under A2). Under A2, let `u` be a unit
vector such that `u/μ(u)` has a unique supporting functional `r_u`. Then `r_u ∈ D`; for the
canonical family `G_{r_u}`, almost surely every ray accumulating at `u` coalesces with it; and
almost surely no two disjoint rays accumulate at `u` and no bigeodesic has an arm accumulating at
`u`. -/
theorem fixed_direction_coalescence (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane) (hu : ‖u‖ = 1)
    (ru : Plane →L[ℝ] ℝ)
    (hru : {r : Plane →L[ℝ] ℝ | IsSupporting μ r ∧ r ((μ.1 u)⁻¹ • u) = 1} = {ru}) :
    ru ∈ slopeSet P ∧
      (∀ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P G ru →
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, u ∈ dir g → Coalesce g (G ω x)) ∧
      ∀ᵐ ω ∂P, (¬ ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
          Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h) ∧
        ¬ ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.FixedDirection.fixed_direction_coalescence P hP μ hμ u hu ru hru
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
