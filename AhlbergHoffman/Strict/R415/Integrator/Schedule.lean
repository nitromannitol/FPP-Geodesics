/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.HLocal

/-! # Collecting uniform scale thresholds on one schedule

This module proves the threshold junction, assuming a common pure numeric plan,
satisfiability of the side conditions uniformly in the preexisting threshold, and the
recipe theorems. It does not assert those inputs or define other random fields.

Returning bounds before an arbitrary threshold avoids a circular choice.
The collector multiplies moduli and takes maxima of lower scale bounds.
All input roads then use exactly the same schedule and the same world.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Integrator

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]

abbrev ThresholdFamily (K : FlatFace μ → Constants) :=
  (f : FlatFace μ) → Request (K f) → (C c₀ : ℝ) → 0 < C → 0 < c₀ → ℕ+ × ℕ+

/-- The common constants and plan are fixed before the threshold family. -/
def withThreshold (K : FlatFace μ → Constants)
    (B : (f : FlatFace μ) → Request (K f) → Plan f) (t : ThresholdFamily K) : Schedule μ :=
  ⟨K, B, t⟩

/-- A typed owner condition for every threshold on the SAME plan family. -/
abbrev RunCondition (P : Measure Config) [IsProbabilityMeasure P] (p : ℝ)
    (K : FlatFace μ → Constants) (B : (f : FlatFace μ) → Request (K f) → Plan f) :=
  (t : ThresholdFamily K) → Run P p (withThreshold K B t) → Prop

/-- The exact threshold satisfiability contract requested from each owner.
The witness bounds depend on the fixed plan, C and c₀, but precede the
arbitrary threshold and do not inspect input roads. -/
def UniformBounds {K : FlatFace μ → Constants}
    {B : (f : FlatFace μ) → Request (K f) → Plan f} (R : RunCondition P p K B) : Prop :=
  ∃ b : ThresholdFamily K, ∀ t, ∀ I : Run P p (withThreshold K B t),
    ((b I.f I.request I.C I.c₀ I.hC I.hc₀).1 : ℕ) ∣ (I.n : ℕ) →
    (b I.f I.request I.C I.c₀ I.hC I.hc₀).2 ≤ I.n → R t I

/-- Finite conjunction preserves the threshold contract. No road is moved
between different schedules and no threshold is chosen from itself. -/
theorem UniformBounds.and {K : FlatFace μ → Constants}
    {B : (f : FlatFace μ) → Request (K f) → Plan f}
    {R T : RunCondition P p K B} (hR : UniformBounds R) (hT : UniformBounds T) :
    UniformBounds (fun t I => R t I ∧ T t I) := by
  obtain ⟨b, hb⟩ := hR
  obtain ⟨c, hc⟩ := hT
  refine ⟨fun f r C c₀ hC hc₀ =>
    ((b f r C c₀ hC hc₀).1 * (c f r C c₀ hC hc₀).1,
      max (b f r C c₀ hC hc₀).2 (c f r C c₀ hC hc₀).2), ?_⟩
  intro t I hdiv hlarge
  have hleft : ((b I.f I.request I.C I.c₀ I.hC I.hc₀).1 : ℕ) ∣ (I.n : ℕ) :=
    (show ((b I.f I.request I.C I.c₀ I.hC I.hc₀).1 : ℕ) ∣
      ((b I.f I.request I.C I.c₀ I.hC I.hc₀).1 * (c I.f I.request I.C I.c₀ I.hC I.hc₀).1 : ℕ+)
      from ⟨_, rfl⟩).trans hdiv
  have hright : ((c I.f I.request I.C I.c₀ I.hC I.hc₀).1 : ℕ) ∣ (I.n : ℕ) :=
    (show ((c I.f I.request I.C I.c₀ I.hC I.hc₀).1 : ℕ) ∣
      ((b I.f I.request I.C I.c₀ I.hC I.hc₀).1 * (c I.f I.request I.C I.c₀ I.hC I.hc₀).1 : ℕ+)
      from ⟨_, Nat.mul_comm _ _⟩).trans hdiv
  exact ⟨hb t I hleft ((le_max_left _ _).trans hlarge),
    hc t I hright ((le_max_right _ _).trans hlarge)⟩

/-- Instantiate the returned bound family as the actual schedule threshold. -/
theorem UniformBounds.exists_threshold {K : FlatFace μ → Constants}
    {B : (f : FlatFace μ) → Request (K f) → Plan f}
    {R : RunCondition P p K B} (hR : UniformBounds R) :
    ∃ t : ThresholdFamily K, ∀ I : Run P p (withThreshold K B t), R t I := by
  obtain ⟨t, ht⟩ := hR
  exact ⟨t, fun I => ht t I I.divisible I.large⟩

end AhlbergHoffman.Strict.R415.Integrator
