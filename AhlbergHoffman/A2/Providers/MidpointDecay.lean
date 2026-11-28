/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.PartC

/-!
# Proof of `AhlbergHoffman.A2.midpoint_decay`

Theorem 2.1 of Ahlberg and Hoffman under A2: the sequence form is `PartC.tendsto_midpoint_seq` and
the uniform form `PartC.tendsto_midpoint_uniform`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Providers.MidpointDecay

/-- **Midpoint decay.** Under A2, for all deterministic sequences `u_k, v_k ∈ ℤ²`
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
  ⟨PartC.tendsto_midpoint_seq P hP, PartC.tendsto_midpoint_uniform P hP⟩

end AhlbergHoffman.A2.Providers.MidpointDecay
