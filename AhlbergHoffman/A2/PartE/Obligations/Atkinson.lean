/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Order.Filter.AtTopBot.Basic
import AhlbergHoffman.A2.PartE.Infra.Atkinson.Inverse
import AhlbergHoffman.A2.PartE.Route.AtkinsonFinal
import AhlbergHoffman.A2.PartE.Route.InverseSubsystem
import AhlbergHoffman.A2.PartE.Route.KacLastVisit

/-!
# Induced Atkinson recurrence

The induced recurrence lemma for zero-conditional-drift cocycles, and the first-return constructions it uses
(two-sided Poincaré-recurrent subsets and first-return maps, also used in the last step of the contour bigeodesic
theorem). The statements are about an abstract measure-preserving system `(X, μ, T)`, invertible
with inverse `R` where stated (Kac's bound needs no inverse); a last lemma passes from an inverse almost everywhere (the
crossing system) to an invertible system on an invariant set of full measure. Nothing here depends on the
definitions of `PartE.Core`.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartE

/-- **Two-sided Poincaré recurrence.**
For an invertible measure-preserving map `T` (inverse `R`) of a finite measure space, every
measurable set `U` has a measurable subset `U'` of full measure in `U` every point of which returns to `U'`
infinitely often under `T` and under `R`. The argument: Poincaré recurrence for `T` and `R` (both conservative) gives the points of `U` that visit
`U` infinitely often in both directions, and a visit of such a point is again such a point (`R ∘ T = id`). -/
theorem exists_twoSided_recurrent_subset {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T R : X → X} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hRT : LeftInverse R T) (hTR : RightInverse R T) {U : Set X} (hU : MeasurableSet U) :
    ∃ U' ⊆ U, MeasurableSet U' ∧ μ (U \ U') = 0 ∧
      ∀ x ∈ U', (∃ᶠ n in atTop, T^[n] x ∈ U') ∧ (∃ᶠ n in atTop, R^[n] x ∈ U') := by
  exact exists_twoSided_recurrent_subset_of_inverse hT hR hRT hTR hU

/-- **The first-return map.** Let `T` be an
invertible measure-preserving map (inverse `R`) of a finite measure space and `U` a measurable set every point of
which returns to `U` under `T` and under `R`. Then the first return time `r(x) = min {k ≥ 1 : T^k x ∈ U}` is
realized by a measurable function `r` (equal to it on `U`), and the first-return map `T_U(x) = T^{r(x)} x` maps
`U` bijectively onto `U` and preserves `μ` restricted to `U`. The argument: the first backward return of
`T_U(x)` is `x`, so the backward first-return map inverts `T_U`; disjointness of the excursions
`{T^j x : x ∈ U, 0 ≤ j < r(x)}` and measure preservation of `T` give the invariance of `μ|_U`. -/
theorem exists_firstReturn_measurePreserving {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T R : X → X} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hRT : LeftInverse R T) (hTR : RightInverse R T) {U : Set X} (hU : MeasurableSet U)
    (hret : ∀ x ∈ U, (∃ k, 1 ≤ k ∧ T^[k] x ∈ U) ∧ ∃ k, 1 ≤ k ∧ R^[k] x ∈ U) :
    ∃ r : X → ℕ, Measurable r ∧
      (∀ x ∈ U, 1 ≤ r x ∧ T^[r x] x ∈ U ∧ ∀ j, 1 ≤ j → j < r x → T^[j] x ∉ U) ∧
      Measurable (fun x => T^[r x] x) ∧
      MapsTo (fun x => T^[r x] x) U U ∧ InjOn (fun x => T^[r x] x) U ∧
      SurjOn (fun x => T^[r x] x) U U ∧
      MeasurePreserving (fun x => T^[r x] x) (μ.restrict U) (μ.restrict U) := by
  exact exists_firstReturn_measurePreserving_of_inverse hT hR hRT hTR hU hret

/-- **Kac's bound.** If `T` preserves `μ` and `r` is the first return time to a measurable set `U` (on `U`), then
`∫_U r dμ ≤ μ(X)`. No inverse of `T` is needed. The argument (last visits): put `A_j = {x ∈ U : r(x) > j}`; for
`N ∈ ℕ` the sets `T^{-(N-j)} A_j`, `0 ≤ j ≤ N`, are pairwise disjoint (a point of the `j`-th set has its last visit to
`U` among the times `0, …, N` at time `N - j`) and `μ(T^{-(N-j)} A_j) = μ(A_j)`, so `∑_{j ≤ N} μ(A_j) ≤ μ(X)`; and
`∫_U r dμ = ∑_j μ(A_j)`. (For an invertible `T` these are the disjoint excursion towers
`{T^j x : x ∈ U, 0 ≤ j < r(x)}`.) -/
theorem lintegral_firstReturn_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {U : Set X} (hU : MeasurableSet U) {r : X → ℕ} (hr : Measurable r)
    (hfirst : ∀ x ∈ U, 1 ≤ r x ∧ T^[r x] x ∈ U ∧ ∀ j, 1 ≤ j → j < r x → T^[j] x ∉ U) :
    ∫⁻ x in U, (r x : ℝ≥0∞) ∂μ ≤ μ univ := by
  exact lintegral_firstReturn_le_route hT hU hr hfirst

/-- **Recurrence of a cocycle with sublinear sums.** Let `S` preserve a finite measure `ν` and let `g` be
measurable with `k⁻¹ ∑_{i<k} g(S^i y) → 0` for `ν`-a.e. `y`. Then for every `ε > 0`, `ν`-a.e. `y` satisfies
`|∑_{i<k} g(S^i y)| < ε` for infinitely many `k`. The argument: if `E = {y : |S_k(y)| ≥ ε ∀ k ≥ K}` had
positive measure, a greedy `K`-separated subset of the visits to `E` before `N` gives at least
`K⁻¹ #{i < N : S^i y ∈ E}` partial sums pairwise `ε` apart in `[-max_{i<N}|S_i|, max_{i<N}|S_i|]`; dividing by
`N` and Birkhoff's theorem (for `1_E`; `AhlbergHoffman.Infra.Ergodic`) give `E[1_E | 𝓘_S] = 0` a.e., while
`∫_E E[1_E | 𝓘_S] dν = ∫ E[1_E | 𝓘_S]² dν > 0`, a contradiction. -/
theorem ae_frequently_abs_birkhoffSum_lt {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasure ν] {S : Y → Y} (hS : MeasurePreserving S ν ν) {g : Y → ℝ} (hg : Measurable g)
    (havg : ∀ᵐ y ∂ν, Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, g (S^[i] y)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ y ∂ν, ∃ᶠ k in atTop, |∑ i ∈ Finset.range k, g (S^[i] y)| < ε := by
  exact ae_frequently_abs_birkhoffSum_lt_route hS hg havg hε

/-- **The induced cocycle has zero average.** Let `T` be an invertible measure-preserving map (inverse `R`) of a probability
space, `f` integrable with `E[f | 𝓘_T] = 0` a.e., `U` measurable, and `r` the first return time to `U`
(measurable, with first-return map `T_U` preserving `μ|_U`). Then for a.e. `x ∈ U` the induced cocycle
`f_U(x) = ∑_{j<r(x)} f(T^j x)` satisfies `k⁻¹ ∑_{i<k} f_U(T_U^i x) → 0`. The argument:
`∑_{i<k} f_U(T_U^i x) = S_{n_k(x)}(x)` with `n_k(x) = ∑_{i<k} r(T_U^i x) ≥ k`; Birkhoff's theorem
(`AhlbergHoffman.Infra.Ergodic`) gives `n⁻¹ S_n → E[f | 𝓘_T] = 0` a.e. and, applied to `r` on `(U, μ|_U, T_U)` (`r`
integrable on `U` by Kac's bound), `k⁻¹ n_k → ρ ∈ [1, ∞)` a.e. on `U`. -/
theorem ae_tendsto_inducedSum_div {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T R : X → X} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hRT : LeftInverse R T) (hTR : RightInverse R T) {f : X → ℝ} (hf : Integrable f μ)
    (hf0 : μ[f | MeasurableSpace.invariants T] =ᵐ[μ] 0) {U : Set X} (hU : MeasurableSet U)
    {r : X → ℕ} (_hr : Measurable r)
    (hfirst : ∀ x ∈ U, 1 ≤ r x ∧ T^[r x] x ∈ U ∧ ∀ j, 1 ≤ j → j < r x → T^[j] x ∉ U)
    (hTU : MeasurePreserving (fun x => T^[r x] x) (μ.restrict U) (μ.restrict U)) :
    ∀ᵐ x ∂μ, x ∈ U → Tendsto (fun k : ℕ => (k : ℝ)⁻¹ *
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (r ((fun y => T^[r y] y)^[i] x)),
        f (T^[j] ((fun y => T^[r y] y)^[i] x))) atTop (𝓝 0) := by
  exact ae_tendsto_inducedSum_div_route hT hR hRT hTR hf hf0 hU hfirst hTU

/-- **Induced Atkinson recurrence** for zero-conditional-drift cocycles. Let `(X, μ, T)` be an invertible
probability-preserving system (inverse `R`), `f ∈ L¹(μ)` with `E_μ[f | 𝓘_T] = 0` a.e., where `𝓘_T` is the
σ-algebra of `T`-invariant measurable sets, and `S_n(x) = ∑_{j<n} f(T^j x)`. Then for every measurable `U` and
`ε > 0`, `μ`-a.e. `x ∈ U` satisfies `T^n x ∈ U` and `|S_n(x)| < ε` for infinitely many `n`. The argument: restrict
`U` to its two-sided recurrent full subset (two-sided recurrence), pass to the first-return system (the first-return map and Kac's bound), whose induced
sums `S_k^{(U)}(x) = S_{n_k(x)}(x)` have zero average (the induced cocycle has zero average), and apply the recurrence of a cocycle with sublinear sums to it (after replacing `f` by a
measurable version, which changes the sums `S_n` only on a null set). -/
theorem induced_atkinson {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T R : X → X} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hRT : LeftInverse R T) (hTR : RightInverse R T) {f : X → ℝ} (hf : Integrable f μ)
    (hf0 : μ[f | MeasurableSpace.invariants T] =ᵐ[μ] 0) {U : Set X} (hU : MeasurableSet U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, x ∈ U → ∃ᶠ n in atTop, T^[n] x ∈ U ∧ |∑ j ∈ Finset.range n, f (T^[j] x)| < ε := by
  exact induced_atkinson_of_inverse hT hR hRT hTR hf hf0 hU hε

/-- **An inverse almost everywhere gives an invertible system on an invariant set of full measure.** Let `T` and `R`
preserve `μ`, with `R (T x) = x` and `T (R x) = x` for `μ`-almost every `x`. Then there is a measurable set `X'` of
full measure, mapped into itself by `T` and by `R`, on which `R ∘ T` and `T ∘ R` are the identity; the restrictions
`T', R' : X' → X'` preserve the restriction of `μ` to `X'` (`μ.comap (↑)`) and are mutually inverse. The argument: let
`N` be a measurable null set containing the points where an inverse relation fails (`toMeasurable`) and `X'` the set
of points all of whose images under finite words in `T`, `R` avoid `N`; each word is measurable and preserves `μ`, so
`X'ᶜ` is a countable union of null sets; `X'` is invariant by construction; for a measurable `A ⊆ X'`,
`μ(X' ∩ T⁻¹ A) = μ(T⁻¹ A) = μ(A)`. This is needed because the crossing system has `S⁻¹ ∘ S = id`
only almost surely; one passes to an invariant full subsystem before applying the recurrence constructions above. -/
theorem exists_invariant_inverse_subsystem {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T R : X → X} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hinv : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x) :
    ∃ (X' : Set X) (hTX : MapsTo T X' X') (hRX : MapsTo R X' X'), MeasurableSet X' ∧ μ X'ᶜ = 0 ∧
      (∀ x ∈ X', R (T x) = x ∧ T (R x) = x) ∧
      MeasurePreserving (hTX.restrict T X' X') (μ.comap Subtype.val) (μ.comap Subtype.val) ∧
      MeasurePreserving (hRX.restrict R X' X') (μ.comap Subtype.val) (μ.comap Subtype.val) ∧
      LeftInverse (hRX.restrict R X' X') (hTX.restrict T X' X') ∧
      RightInverse (hRX.restrict R X' X') (hTX.restrict T X' X') := by
  exact exists_invariant_inverse_subsystem_route hT hR hinv

end AhlbergHoffman.A2.PartE
