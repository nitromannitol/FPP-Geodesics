/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.FirstSuccessAuxGeometry

/-!
# Integral bound at the first success

Source: Part I, Section 3 (the first success J, its geometric tail, Cauchy-Schwarz on {J = l} for large l).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Integral bound at the first success** (Part I, Section 3). Let `W l` be measurable events such that
`P(no success among the first L) ≤ q^L`, and `X ≤ Θ_l + ν_l` on `W l` with `Θ_l ≥ 0` integrable, `ν_l ≥ 0` constants and
`‖Θ_l + ν_l‖₂ ≤ c_l`. Then for every `L₀`, `E X ≤ ∑_{l<L₀} (E Θ_l + ν_l q^l) + ∑_{l ≥ L₀} (√q)^l c_l`. -/
theorem integral_le_add_tsum_of_firstSuccess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℕ → Set Ω) (hW : ∀ l, MeasurableSet (W l)) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hmiss : ∀ L : ℕ, P (⋂ l ∈ Finset.range L, (W l)ᶜ) ≤ ENNReal.ofReal (q ^ L))
    (X : Ω → ℝ) (hX : Integrable X P) (Θ : ℕ → Ω → ℝ) (ν c : ℕ → ℝ) (hΘm : ∀ l, Measurable (Θ l))
    (hΘ0 : ∀ l ω, 0 ≤ Θ l ω) (hΘi : ∀ l, Integrable (Θ l) P) (hν0 : ∀ l, 0 ≤ ν l) (hc0 : ∀ l, 0 ≤ c l)
    (hXΘ : ∀ l, ∀ ω ∈ W l, X ω ≤ Θ l ω + ν l)
    (hL2 : ∀ l, eLpNorm (fun ω => Θ l ω + ν l) 2 P ≤ ENNReal.ofReal (c l))
    (hsum : Summable fun l : ℕ => Real.sqrt q ^ l * c l) (L₀ : ℕ) :
    ∫ ω, X ω ∂P ≤ ∑ l ∈ Finset.range L₀, (∫ ω, Θ l ω ∂P + ν l * q ^ l) +
      ∑' l : ℕ, Real.sqrt q ^ (l + L₀) * c (l + L₀) := by
  exact FirstSuccessAux.integral_le_add_tsum P W hW q hq0 hq1 hmiss X hX Θ ν c hΘm hΘ0 hΘi hν0 hc0
    hXΘ hL2 hsum L₀

end AhlbergHoffman.Ordinary
