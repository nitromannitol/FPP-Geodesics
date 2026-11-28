-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Set.Countable
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.Providers.CyclicOrder

/-!
# Theorem A (iii): canonical families are ordered like their normals

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) line 164: "Every
prescribed countable collection of canonical families has the counterclockwise cyclic planar order
of its supporting normals, simultaneously at all roots." The planar order of ends is Lemma 2.5
(lines 374, 381); the order of normals is line 122. See `docs/A2-SURFACE.md`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- **Theorem A (iii)** (A2-final 164). Under A2, for a countable set `S` of slopes with canonical
families `G r` (`r ∈ S`), almost surely, at every root, the ends of `G r₁, G r₂, G r₃` are in
counterclockwise order exactly when `r₁, r₂, r₃` are. -/
theorem canonicalFamily_cyclic_order (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (S : Set (Plane →L[ℝ] ℝ)) (hS : S.Countable)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ r ∈ S, IsCanonicalFamily P (G r) r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ r₁ ∈ S, ∀ r₂ ∈ S, ∀ r₃ ∈ S,
      (EndsCCW (G r₁ ω x) (G r₂ ω x) (G r₃ ω x) ↔ SlopeCCW r₁ r₂ r₃) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.CyclicOrder.canonicalFamily_cyclic_order P hP S hS G hG
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
