-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Topology.Connected.Basic
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Providers.SlopeBijection

/-!
# Theorem A (i): environmental coalescing families and their slopes

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) line 162: "The
asymptotic slope map is a bijection from environmental coalescing families, modulo `P`-almost-sure
all-root equality, onto `D`. For each fixed `r ∈ D`, its canonical family `G_r` satisfies
`B_r(0,z) = r(z) + o(|z|)` uniformly in `z ∈ ℤ²`, `Dir(G_r(x)) ⊂ S_r`, and finite ancestor sets
at every vertex; its common direction set is a deterministic nonempty compact connected subarc of
`S_r`." Ancestors: line 124; `S_r`: line 122. See `docs/A2-SURFACE.md`.

`D` is by definition the image of the slope map (`slopeSet`), and `B_r(0,z) = r(z) + o(|z|)` is the
definition of the slope (`IsCanonicalFamily`); the anchor states the remaining content: every
family has a slope, two families with the same slope agree almost surely at all roots, and the
direction and ancestry properties.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- **Theorem A (i)** (A2-final 162). Under A2, every environmental coalescing family has an
asymptotic slope; two families with the same slope agree almost surely at every root; and every
family `G_r` with slope `r` has, almost surely, directions in the contact arc `S_r` and finite
ancestor sets at every vertex, and a deterministic common direction set, a nonempty compact
connected subset of `S_r`. -/
theorem coalescingFamily_slope_bijection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    (∀ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCoalescingFamily P G →
      ∃ r : Plane →L[ℝ] ℝ, IsCanonicalFamily P G r) ∧
    (∀ (G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Plane →L[ℝ] ℝ), IsCanonicalFamily P G r →
      IsCanonicalFamily P H r → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x) ∧
    ∀ (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Plane →L[ℝ] ℝ), IsCanonicalFamily P G r →
      (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc μ r) ∧
      (∀ᵐ ω ∂P, ∀ y : ℤ × ℤ, {x : ℤ × ℤ | ∃ k : ℕ, G ω x k = y}.Finite) ∧
      ∃ K ⊆ contactArc μ r, IsCompact K ∧ IsConnected K ∧
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) = K :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.SlopeBijection.coalescingFamily_slope_bijection P hP μ hμ
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
