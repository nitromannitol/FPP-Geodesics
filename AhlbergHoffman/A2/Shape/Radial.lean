/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Basic
public import Mathlib.Probability.IdentDistrib
public import AhlbergHoffman.A2.Shape.RadialAux
public import AhlbergHoffman.A2.Shape.ShiftAction

/-!
# Radial limits

For fixed `q`, `T(mq, nq)` is subadditive under `θ_q`, so Kingman's theorem (the
non-ergodic form `exists_tendsto_div_of_subadditive` of `Infra/Ergodic/Kingman.lean`) gives a
`θ_q`-invariant limit `μ̃(q) = lim T(0, nq)/n` with `E μ̃(q) = inf_n E[T(0, nq)]/n = μ(q)`.
For every `h`, `|T(0, nq) - T(h, h + nq)| ≤ T(0, h) + T(nq, h + nq)`; the last term has the
law of `T(0, h)`, so it is `o(n)` almost surely (identically distributed integrable variables
are `o(n)`, by Borel–Cantelli). Hence `μ̃(q) ∘ θ_h = μ̃(q)` almost surely for every `h`, and by
full-group ergodicity `μ̃(q) = μ(q)` almost surely.

The Borel–Cantelli argument gives almost sure convergence directly, rather than convergence in
probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

variable {P : Measure Config}

/-- **Kingman's limit along a direction**: `T(0, n q)/n` converges almost surely
to a measurable integrable function whose mean is the time constant. -/
theorem exists_ae_tendsto_passageTime_div [IsProbabilityMeasure P]
    (hinv : IsTranslationInvariant P) (hm : HasMomentTwoPlus P) (q : ℤ × ℤ) :
    ∃ g : Config → ℝ, Measurable g ∧ Integrable g P ∧ ∫ ω, g ω ∂P = timeConstant P q ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (passageTime ω 0 (n • q) : ℝ) / n) atTop (𝓝 (g ω)) :=
  exists_ae_tendsto_passageTime_div' hinv hm q

/-- **Identically distributed integrable variables are `o(n)`** (by
Borel–Cantelli). -/
theorem ae_tendsto_div_natCast_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {Y : ℕ → Ω → ℝ} (hX : Integrable X μ)
    (hY : ∀ n, IdentDistrib (Y n) X μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => Y n ω / n) atTop (𝓝 0) :=
  ae_tendsto_div_natCast_of_identDistrib' hX hY

/-- **Radial limits**: under full-group ergodicity and A2 (ii), for every
`q ∈ ℤ²`, almost surely `T(0, n q)/n → μ(q)`. -/
theorem ae_tendsto_passageTime_div_timeConstant [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) (hm : HasMomentTwoPlus P) (q : ℤ × ℤ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (passageTime ω 0 (n • q) : ℝ) / n) atTop
      (𝓝 (timeConstant P q)) := by
  obtain ⟨g, hgm, -, hgint, hg⟩ := exists_ae_tendsto_passageTime_div hP.1 hm q
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_latticeShift hP hgm
    (ae_comp_latticeShift_eq_of_tendsto hP.1 hm q hg)
  have hcT : c = timeConstant P q := by
    rw [← hgint, integral_congr_ae hc]
    simp
  filter_upwards [hg, hc] with ω h1 h2
  rwa [h2, hcT] at h1

end AhlbergHoffman.A2
