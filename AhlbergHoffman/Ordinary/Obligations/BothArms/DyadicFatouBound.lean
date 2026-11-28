/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import AhlbergHoffman.Ordinary.Obligations.BothArms.DyadicFatouBoundAuxMain

/-!
# The Fatou bound of Section 13

Source: Part I, Section 13 ((13.1) E X_t ≤ k |r(J)|, independent of depth and of M; successors in the nested intervals go to infinity with depth; liminf_t X_t ≥ Mδ on the marking event; by Fatou Mδ P(0 is marked) ≤ k |r(J)|).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The Fatou bound of Section 13** (Part I, Section 13). Let `θ` preserve `P`, `N` be a measurable set of marks with
measurable coefficient `σ` taking values in `[lo, hi]` (never a dyadic division point of `[lo, hi]`) and measurable
nonnegative values `D ω j`; suppose that at every pair of marks `i < j` with coefficients in a common interval
`(α, β) ⊆ [lo, hi]` one has `D (θ^[i] ω) (j - i) ≤ A_{α,β} ω i j` for additive `A_{α,β}` with growth `kk (β - α)` per
index, that distinct marks have distinct coefficients, and that `D ω j ≥ Mδ` for all large `j` at a mark `ω`. Then
`Mδ P(N) ≤ kk (hi - lo)`. -/
theorem ofReal_mul_measure_marked_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ω → Ω) (hθ : MeasurePreserving θ P P) (N : Set Ω) (hN : MeasurableSet N) (σ : Ω → ℝ)
    (hσ : Measurable σ) (D : Ω → ℕ → ℝ) (hD : ∀ j : ℕ, Measurable fun ω => D ω j) (hD0 : ∀ ω j, 0 ≤ D ω j)
    (lo hi kk Mδ : ℝ) (hlh : lo ≤ hi) (hkk : 0 ≤ kk) (_hMδ : 0 ≤ Mδ)
    (A : ℝ → ℝ → Ω → ℕ → ℕ → ℝ)
    (hA : ∀ α β ω i j l, i ≤ j → j ≤ l → A α β ω i j + A α β ω j l = A α β ω i l)
    (hlin : ∀ α β : ℝ, lo ≤ α → α ≤ β → β ≤ hi → ∀ᵐ ω ∂P, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ N' i j : ℕ, i ≤ j → j ≤ N' → A α β ω i j ≤ ((j - i : ℕ) : ℝ) * (kk * (β - α)) + N' * ε N')
    (hbound : ∀ α β : ℝ, lo ≤ α → α ≤ β → β ≤ hi → ∀ᵐ ω ∂P, ∀ i j : ℕ, i < j → θ^[i] ω ∈ N → θ^[j] ω ∈ N →
      α < σ (θ^[i] ω) → σ (θ^[i] ω) < β → α < σ (θ^[j] ω) → σ (θ^[j] ω) < β →
        D (θ^[i] ω) (j - i) ≤ A α β ω i j)
    (hrange : ∀ ω ∈ N, σ ω ∈ Icc lo hi)
    (hnodiv : ∀ᵐ ω ∂P, ω ∈ N → ∀ t l : ℕ, σ ω ≠ lo + (hi - lo) * (l : ℝ) / 2 ^ t)
    (hdist : ∀ᵐ ω ∂P, ∀ i j : ℕ, i < j → θ^[i] ω ∈ N → θ^[j] ω ∈ N → σ (θ^[i] ω) ≠ σ (θ^[j] ω))
    (hev : ∀ᵐ ω ∂P, ω ∈ N → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → Mδ ≤ D ω j) :
    ENNReal.ofReal Mδ * P N ≤ ENNReal.ofReal (kk * (hi - lo)) := by
  exact DyadicFatouBoundAux.ofReal_mul_measure_le θ hθ N hN σ hσ D hD hD0 lo hi kk Mδ hlh hkk A hA hlin hbound
    hrange hnodiv hdist hev

end AhlbergHoffman.Ordinary
