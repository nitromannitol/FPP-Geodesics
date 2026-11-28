/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import AhlbergHoffman.Ordinary.Obligations.Contact.SummingLemmaAuxGeometry

/-!
# The summing lemma (8.3)

Source: Part I, Section 8 ((8.3): the summing lemma between consecutive marked sites).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The summing lemma (8.3)** (Part I, Section 8). Let `θ` preserve the probability measure `P`, let a measurable
event `M` mark the indices `i` with `θ^i ω ∈ M`, and let `Z ≥ 0` be measurable and zero off `M`. Let `A ω` be an
additive function of index pairs with `A i j ≤ (j - i) λ + o(N)` uniformly for `0 ≤ i ≤ j ≤ N`, for a constant
`λ ≥ 0`, and suppose `Z (θ^i ω) ≤ A ω i j` whenever `i < j` are consecutive marks. Then `∫ Z ≤ λ`. -/
theorem lintegral_ofReal_le_of_summing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ω → Ω) (hθ : MeasurePreserving θ P P) (M : Set Ω) (hM : MeasurableSet M) (Z : Ω → ℝ)
    (hZ : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZM : ∀ ω, ω ∉ M → Z ω = 0) (A : Ω → ℕ → ℕ → ℝ)
    (hA : ∀ ω i j k, i ≤ j → j ≤ k → A ω i j + A ω j k = A ω i k) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlin : ∀ᵐ ω ∂P, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ N i j : ℕ, i ≤ j → j ≤ N → A ω i j ≤ ((j - i : ℕ) : ℝ) * lam + N * ε N)
    (hmark : ∀ᵐ ω ∂P, ∀ i j : ℕ, i < j → θ^[i] ω ∈ M → θ^[j] ω ∈ M →
      (∀ m, i < m → m < j → θ^[m] ω ∉ M) → Z (θ^[i] ω) ≤ A ω i j) :
    ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P ≤ ENNReal.ofReal lam := by
  have _ := hM
  exact SummingLemmaAux.lintegral_ofReal_le_aux P θ hθ M Z hZ hZ0 hZM A hA lam hlam hlin hmark

end AhlbergHoffman.Ordinary
