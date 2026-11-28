-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Providers.MidpointDecay

/-!
# Theorem 1.1: unconditional midpoint decay under A2

A2 frozen surface theorem (DRAFT). Source: A2-final (`sources/a2/combined.tex`) lines 130–140,
the sequence form (1.2) and the uniform form (1.3), stated there as equivalent; `‖x‖_∞` and
`Geo(x, y)` are fixed at line 80. See `docs/A2-SURFACE.md`.

The event "some geodesic walk from `u` to `v` visits `0`" contains `{0 ∈ Geo(u, v)}` and agrees with
it on the almost sure event where all weights are positive and finite geodesics are unique (the
shape-layer target T3), as in the frozen A1 `midpoint_problem`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2

/-- **Theorem 1.1** (A2-final 130–140). Under A2, for all deterministic sequences `u_k, v_k ∈ ℤ²`
with `min(‖u_k‖_∞, ‖v_k‖_∞) → ∞`, `P(0 ∈ Geo(u_k, v_k)) → 0`; equivalently
`sup_{min(‖u‖_∞, ‖v‖_∞) ≥ R} P(0 ∈ Geo(u, v)) → 0` as `R → ∞`. -/
theorem midpoint_decay (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    (∀ u v : ℕ → ℤ × ℤ,
      Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop →
      Tendsto (fun k => P {ω | ∃ p : grid.Walk (u k) (v k), IsGeodesic ω p ∧
        (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0)) ∧
    Tendsto (fun R : ℕ => ⨆ (u : ℤ × ℤ) (v : ℤ × ℤ)
        (_ : (R : ℤ) ≤ min (max |u.1| |u.2|) (max |v.1| |v.2|)),
        P {ω | ∃ p : grid.Walk u v, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AhlbergHoffman.A2.Providers.MidpointDecay.midpoint_decay P hP
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.A2
-- FROZEN_ANCHOR_SUFFIX_END
