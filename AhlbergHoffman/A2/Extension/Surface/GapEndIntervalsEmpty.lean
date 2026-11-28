-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Extension.Providers.GapEndIntervalsEmpty

/-!
# Theorem 1.2 (i) of A2T-final: every complementary corner end interval is empty

A2 extension (A2-T) frozen root T0 (DRAFT). Source: A2T-final (`sources/a2t/proof.tex`) line 140,
Theorem 1.2 (i) (`thm:ah25`): "(Emptiness of all complementary corner end intervals) For every
connected component `J = (a,b)` of `𝒮 \ D`, `P(𝒪_J = ∅) = 1`", proved as Theorem 6.6 (lines
657–719).
Definitions: lines 77 (rays, global ends), 133 (environmental coalescing families, `D`, the
components `J = (a,b)`, the end interval `𝒪_J` of global ends strictly between `end(G_a)` and
`end(G_b)` in counterclockwise order, and its rays `𝒪_J(x)` at a root `x`), 244 and 251 (Lemma 2.3:
the counterclockwise circular order of global ends) and 356 (Theorem A (i): the canonical family
`G_r`). See `docs/A2T-SURFACE.md`.

A component `J = (a, b)` is `IsGap (slopeSet P) a b`; `G a` and `G b` are any versions of the
canonical families at its endpoints (A2 convention C1); a ray `g` from `x` lies in `𝒪_J(x)` when its
end lies strictly counterclockwise between those of `G_a(x)` and `G_b(x)`, and `𝒪_J` is empty when
`𝒪_J(x)` is empty at every root `x`. The countably many components share one almost sure event, as
in the proof of Theorem 1.2 (ii) (line 722).
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- **Theorem 1.2 (i), empty corner end intervals** (A2T-final 140; Theorem 6.6, 657–659). Under
A2, for canonical families `G_a, G_b` at the endpoints of every component `J = (a, b)` of `𝒮 \ D`,
almost surely, for every component `J` and every root `x`, no ray from `x` has its end strictly
counterclockwise between those of `G_a(x)` and `G_b(x)`: every end interval `𝒪_J` is empty. -/
theorem gap_end_intervals_empty (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) :
    ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Extension.Providers.GapEndIntervalsEmpty.gap_end_intervals_empty P hP G hG
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
