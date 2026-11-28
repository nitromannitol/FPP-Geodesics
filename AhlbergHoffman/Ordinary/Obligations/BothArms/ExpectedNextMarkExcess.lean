/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import AhlbergHoffman.Ordinary.Obligations.Contact.SummingLemma
public import AhlbergHoffman.Ordinary.Obligations.BothArms.ExpectedNextMarkExcessAuxGeometry

/-!
# The next-mark array has expectation at most the linear rate (13.1)

Source: Part I, Section 13 (for one interval (a, b) keep the marks with coefficient there; at each such i let j(i) be the next of them and put Z_i = d_{q_i}(x_{j(i)}), zero elsewhere; this array is stationary; applying (8.3) gives E Z_0 ≤ k (b - a)).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The next-mark array has expectation at most the linear rate (13.1)** (Part I, Section 13). Let `θ` preserve the
probability measure `P`, `N` be a measurable set of marked indices with measurable coefficient `σ` and measurable
nonnegative values `D ω j`, and let `A` be additive with growth at most `lam` per index, bounding `D (θ^[i] ω) (j - i)`
at any two marks `i < j` with coefficients in `(α, β)`. Then the expectation of the value at the next mark with
coefficient in `(α, β)`, counted at the marks with coefficient in `(α, β)`, is at most `lam`. -/
theorem lintegral_ofReal_next_mark_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ω → Ω) (hθ : MeasurePreserving θ P P) (N : Set Ω) (hN : MeasurableSet N) (σ : Ω → ℝ)
    (hσ : Measurable σ) (D : Ω → ℕ → ℝ) (hD : ∀ j : ℕ, Measurable fun ω => D ω j) (hD0 : ∀ ω j, 0 ≤ D ω j)
    (α β : ℝ) (A : Ω → ℕ → ℕ → ℝ) (hA : ∀ ω i j l, i ≤ j → j ≤ l → A ω i j + A ω j l = A ω i l)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlin : ∀ᵐ ω ∂P, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ N' i j : ℕ, i ≤ j → j ≤ N' → A ω i j ≤ ((j - i : ℕ) : ℝ) * lam + N' * ε N')
    (hbound : ∀ᵐ ω ∂P, ∀ i j : ℕ, i < j → θ^[i] ω ∈ N → θ^[j] ω ∈ N → α < σ (θ^[i] ω) → σ (θ^[i] ω) < β →
      α < σ (θ^[j] ω) → σ (θ^[j] ω) < β → D (θ^[i] ω) (j - i) ≤ A ω i j) :
    ∫⁻ ω, ENNReal.ofReal
        ((N ∩ {ω | α < σ ω ∧ σ ω < β} ∩ {ω | {j : ℕ | 0 < j ∧ θ^[j] ω ∈ N ∩ {ω' | α < σ ω' ∧ σ ω' < β}}.Nonempty}).indicator
          (fun ω => D ω (sInf {j : ℕ | 0 < j ∧ θ^[j] ω ∈ N ∩ {ω' | α < σ ω' ∧ σ ω' < β}})) ω) ∂P ≤
      ENNReal.ofReal lam := by
  have hθm : Measurable θ := hθ.measurable
  have hM : MeasurableSet (N ∩ {ω | α < σ ω ∧ σ ω < β}) :=
    hN.inter ((measurableSet_lt measurable_const hσ).inter (measurableSet_lt hσ measurable_const))
  refine lintegral_ofReal_le_of_summing P θ hθ (N ∩ {ω | α < σ ω ∧ σ ω < β}) hM _
    (ExpectedNextMarkExcessAux.measurable_nextMarkValue hθm hM D hD)
    (fun ω => Set.indicator_nonneg (fun ω' _ => hD0 _ _) ω)
    (fun ω hω => Set.indicator_of_notMem (fun h => hω h.1) _) A hA lam hlam hlin ?_
  filter_upwards [hbound] with ω hω i j hij hi hj hno
  have hne : {k : ℕ | 0 < k ∧ θ^[k] (θ^[i] ω) ∈ N ∩ {ω' | α < σ ω' ∧ σ ω' < β}}.Nonempty :=
    ⟨j - i, ExpectedNextMarkExcessAux.sub_mem_return hij hj⟩
  have hmem : θ^[i] ω ∈ N ∩ {ω | α < σ ω ∧ σ ω < β} ∩
      {ω | {k : ℕ | 0 < k ∧ θ^[k] ω ∈ N ∩ {ω' | α < σ ω' ∧ σ ω' < β}}.Nonempty} := ⟨hi, hne⟩
  rw [Set.indicator_of_mem hmem, ExpectedNextMarkExcessAux.sInf_return_of_consecutive hij hj hno]
  exact hω i j hij hi.1 hj.1 hi.2.1 hi.2.2 hj.2.1 hj.2.2

end AhlbergHoffman.Ordinary
