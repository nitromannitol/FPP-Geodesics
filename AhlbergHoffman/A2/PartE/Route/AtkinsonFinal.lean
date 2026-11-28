/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Atkinson.Inverse

/-!
# Recurrence of sublinear cocycles and the induced averages

`Infra.Atkinson.Inverse` proves the form `ae_tendsto_inducedSum_div_of_inverse` (with the
integrability of the induced cocycle as an extra conclusion). The statements below need less or
conclude less:

* `ae_frequently_abs_birkhoffSum_lt_route`: a measurable `g` whose Birkhoff averages tend to `0` almost surely is
  recurrent; this is the counting core `ae_frequently_abs_birkhoffSum_lt_of_tendsto_div` (`Infra.Atkinson.Core`),
  which needs only the measurability of `g`.
* `ae_tendsto_inducedSum_div_route`: the second conjunct of `ae_tendsto_inducedSum_div_of_inverse`.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartE

/-- **Recurrence of a cocycle with sublinear sums.** Let `S` preserve a finite measure `ν` and let `g` be
measurable with `k⁻¹ ∑_{i<k} g(S^i y) → 0` for `ν`-a.e. `y`. Then for every `ε > 0`, `ν`-a.e. `y` satisfies
`|∑_{i<k} g(S^i y)| < ε` for infinitely many `k`. The argument: if `E = {y : |S_k(y)| ≥ ε ∀ k ≥ K}` had
positive measure, a greedy `K`-separated subset of the visits to `E` before `N` gives at least
`K⁻¹ #{i < N : S^i y ∈ E}` partial sums pairwise `ε` apart in `[-max_{i<N}|S_i|, max_{i<N}|S_i|]`; dividing by
`N` and Birkhoff's theorem (for `1_E`; `AhlbergHoffman.Infra.Ergodic`) give `E[1_E | 𝓘_S] = 0` a.e., while
`∫_E E[1_E | 𝓘_S] dν = ∫ E[1_E | 𝓘_S]² dν > 0`, a contradiction. -/
theorem ae_frequently_abs_birkhoffSum_lt_route {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasure ν] {S : Y → Y} (hS : MeasurePreserving S ν ν) {g : Y → ℝ} (hg : Measurable g)
    (havg : ∀ᵐ y ∂ν, Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, g (S^[i] y)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ y ∂ν, ∃ᶠ k in atTop, |∑ i ∈ Finset.range k, g (S^[i] y)| < ε := by
  have hlim : ∀ᵐ y ∂ν, Tendsto (fun k : ℕ => birkhoffSum S g k y / k) atTop (𝓝 0) := by
    filter_upwards [havg] with y hy
    refine hy.congr fun k => ?_
    rw [div_eq_inv_mul]
    rfl
  filter_upwards [ae_frequently_abs_birkhoffSum_lt_of_tendsto_div hS hg hlim hε] with y hy
  exact hy

/-- **The induced cocycle has zero average.** Let `T` be an invertible measure-preserving map (inverse `R`) of a probability
space, `f` integrable with `E[f | 𝓘_T] = 0` a.e., `U` measurable, and `r` the first return time to `U`
(measurable, with first-return map `T_U` preserving `μ|_U`). Then for a.e. `x ∈ U` the induced cocycle
`f_U(x) = ∑_{j<r(x)} f(T^j x)` satisfies `k⁻¹ ∑_{i<k} f_U(T_U^i x) → 0`. The argument:
`∑_{i<k} f_U(T_U^i x) = S_{n_k(x)}(x)` with `n_k(x) = ∑_{i<k} r(T_U^i x) ≥ k`; Birkhoff's theorem
(`AhlbergHoffman.Infra.Ergodic`) gives `n⁻¹ S_n → E[f | 𝓘_T] = 0` a.e. and, applied to `r` on `(U, μ|_U, T_U)` (`r`
integrable on `U` by Kac's bound), `k⁻¹ n_k → ρ ∈ [1, ∞)` a.e. on `U`. -/
theorem ae_tendsto_inducedSum_div_route {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T R : X → X} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hRT : LeftInverse R T) (hTR : RightInverse R T) {f : X → ℝ} (hf : Integrable f μ)
    (hf0 : μ[f | MeasurableSpace.invariants T] =ᵐ[μ] 0) {U : Set X} (hU : MeasurableSet U)
    {r : X → ℕ}
    (hfirst : ∀ x ∈ U, 1 ≤ r x ∧ T^[r x] x ∈ U ∧ ∀ j, 1 ≤ j → j < r x → T^[j] x ∉ U)
    (hTU : MeasurePreserving (fun x => T^[r x] x) (μ.restrict U) (μ.restrict U)) :
    ∀ᵐ x ∂μ, x ∈ U → Tendsto (fun k : ℕ => (k : ℝ)⁻¹ *
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (r ((fun y => T^[r y] y)^[i] x)),
        f (T^[j] ((fun y => T^[r y] y)^[i] x))) atTop (𝓝 0) :=
  (ae_tendsto_inducedSum_div_of_inverse hT hR hRT hTR hf hf0 hU hfirst hTU).2

end AhlbergHoffman.A2.PartE
