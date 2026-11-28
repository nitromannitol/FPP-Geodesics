-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeSymmetry
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Providers.SlopeSetCompact

/-!
# Theorem A, preamble: `D` is a compact `D₄`-symmetric subset of `𝒮`

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) line 160: "Under
A2 there exists a deterministic compact, `D_4`-symmetric set `D ⊂ 𝒮` with the following
properties", with `D` the set of slopes of environmental coalescing families (lines 124, 500) and
`𝒮` the supporting functionals (line 122). See `docs/A2-SURFACE.md`; parts (i)–(iv) are the
anchors `coalescingFamily_slope_bijection`, `slopeSet_supports_and_gaps`,
`canonicalFamily_cyclic_order` and `canonicalFamily_monotone_limit`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- **Theorem A, preamble** (A2-final 160). Under A2, the slope set `D` lies in `𝒮`, is compact,
and is invariant under the quarter turn and the reflection of the plane (hence under `D₄`). -/
theorem slopeSet_subset_isCompact_symmetric (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    slopeSet P ⊆ {r | IsSupporting μ r} ∧ IsCompact (slopeSet P) ∧
      ∀ r ∈ slopeSet P, (∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x)) ∧
        ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRefl x) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.SlopeSetCompact.slopeSet_subset_isCompact_symmetric P hP μ hμ
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
