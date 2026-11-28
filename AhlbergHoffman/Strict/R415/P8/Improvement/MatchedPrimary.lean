/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P8.Improvement.Clipping

/-! # Consuming the exact matched cap for the actual primary positive part

The additional variable is the
positive part of the actual minimum, not a numeric surrogate. The cap is
chosen outside the sample quantifier and belongs to the fixed finite menu.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.R415.P8

/-- The exact output predicate of the primary construction. -/
def PrimaryBounds {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (Z W : ℤ → Ω → ℝ) (C₀ C₁ s η M : ℝ) : Prop :=
  (∀ i, Integrable (Z i) Q ∧ Integrable (W i) Q) ∧
  (∫ ω, max (Z 0 ω) 0 ∂Q) ≤ C₀ ∧
  (∫ ω, |Z 0 ω| ∂Q) ≤ C₀ ∧
  (∫ ω, W 0 ω ∂Q) ≤ C₁ * s + η ∧
  M * (Q {ω | M < max (Z 0 ω) 0}).toReal ≤ η

end AhlbergHoffman.Strict.R415.P8
