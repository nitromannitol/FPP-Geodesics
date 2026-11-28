-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Extension.Providers.AllRaysBusemannLinear

/-!
# Theorem 1.2 (ii) of A2T-final: AH Theorem 2.5 under A2

A2 extension (A2-T) frozen root T1 (DRAFT). Source: A2T-final (`sources/a2t/proof.tex`) lines
141–145, Theorem 1.2 (ii) (`thm:ah25`): "(Simultaneous all-ray Busemann linearity and direction
confinement; [AH, Theorem 2.5]) There exists a translation-invariant Borel event `Ω_all ⊆ Ω` with
`P(Ω_all) = 1` on which, simultaneously for every root `y ∈ ℤ²` and every geodesic ray
`g ∈ 𝒯_y(ω)`, there exists a unique supporting linear functional `ρ(g) ∈ D ⊆ 𝒮` such that for
every `x ∈ ℤ²`,
`lim_{N→∞} sup_{y∈ℤ²} sup_{g∈𝒯_y(ω)} sup_{|z|≥N} |B_g(x,x+z) − ρ(g)(z)|/|z| = 0`, (1.4)
and `Dir(g) ⊆ S_{ρ(g)} = {u ∈ S¹ : ρ(g)(u) = μ(u)}`. In particular, `P`-almost surely, for every
`g ∈ 𝒯_0`, `B_g` is asymptotically linear to some supporting functional `ρ(g) ∈ 𝒮`, and `ρ(g)` is
supporting for `B` at `u/μ(u)` for every asymptotic direction `u ∈ Dir(g)`." Definitions: lines
77–87 (rays, `B_g`, asymptotic linearity, `Dir`), 123–131 (`μ`, `𝒮`, supporting functionals,
`S_ρ`), 133 (`D`). See `docs/A2T-SURFACE.md`.

The event is `∀ᵐ` (A2 convention C3: a full-measure property holds on a translation-invariant
Borel event of probability one). The first conjunct gives every ray its unique slope `ρ(g) ∈ D`:
supporting, `B_g` asymptotically linear to it, and `Dir(g) ⊆ S_{ρ(g)}` (`contactArc μ ρ`). The
second conjunct is (1.4): for each test root `x`, `|B_g(x, x + z) − ρ(g)(z)| ≤ ε|z|` for
`|z| ≥ N(ε)`, uniformly over every root `y` and every ray `g` from `y`; it is stated for every slope
to which `B_g` is asymptotically linear, and that slope is `ρ(g)` (it is unique). The rays from `0`
give the frozen A1 form `all_rays_linear` (AH Theorem 2.5).
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- **Theorem 1.2 (ii), AH Theorem 2.5 under A2** (A2T-final 141–145). Under A2, almost surely:
every ray `g` from every root has a unique slope `ρ ∈ D` that is supporting, to which `B_g` is
asymptotically linear, and whose contact arc `S_ρ` contains `Dir(g)`; and for each test root `x`
and `ε > 0` there is `N` with `|B_g(x, x + z) − ρ(z)| ≤ ε |z|` for `|z| ≥ N`, for every ray `g`
from every root and every slope `ρ` to which `B_g` is asymptotically linear. -/
theorem all_rays_busemann_linear (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P,
      (∀ y : ℤ × ℤ, ∀ g ∈ rays ω y, ∃! ρ : Plane →L[ℝ] ℝ, ρ ∈ slopeSet P ∧ IsSupporting μ ρ ∧
        BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ) ∧
      ∀ x : ℤ × ℤ, ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ y : ℤ × ℤ, ∀ g ∈ rays ω y,
        ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B ∧ ∀ ρ : Plane →L[ℝ] ℝ,
          BusemannLinearTo ω g ρ → ∀ z : ℤ × ℤ, N ≤ ‖toPlane z‖ →
            |B x (x + z) - ρ (toPlane z)| ≤ ε * ‖toPlane z‖ :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Extension.Providers.AllRaysBusemannLinear.all_rays_busemann_linear P hP μ hμ
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
