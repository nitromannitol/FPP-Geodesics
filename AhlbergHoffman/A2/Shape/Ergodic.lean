/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Ergodic.TwoSided
public import AhlbergHoffman.A2.Shape.ErgodicAux
public import AhlbergHoffman.A2.Shape.Maximal
public import AhlbergHoffman.A2.Shape.SquareAux
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The square-average ergodic theorem for two commuting maps

Route (the Dunford–Zygmund iteration):

* Wiener's maximal inequality in `L^p`, `p > 1` (Hopf's maximal lemma and integration in `λ`); adapted from
  the weak-type maximal bound and the Marcinkiewicz-type interpolation of
  `LatticeProb/Prob/AkcogluKrengelAE/BirkhoffLpMaximalProved.lean` (Lattice-Probability), with the
  maximal ergodic lemma of `Infra/Ergodic/MaximalLemma.lean`;
* domination of the two-sided averages `(2N+1)⁻¹ ∑_{|i| ≤ N} |f ∘ T^i|` by one `L^r` function
  (`M_i^* ψ ≤ N_{i,+}^* ψ + N_{i,-}^* ψ`);
* the square averages of `f ∈ L^r`, `r > 1`, converge almost everywhere to
  `E[E[f | 𝓘(T₁)] | 𝓘(T₂)]` (two-sided Birkhoff `ae_tendsto_sum_zpow_div_condExp` in each
  coordinate, domination by the previous step, dominated convergence for conditional expectations); no
  commutation is needed;
* for commuting measure-preserving equivalences whose jointly invariant sets are trivial, a
  function invariant almost everywhere under both maps is almost everywhere constant.

`A2/Shape/SpineErgodic.lean` applies the iterated square averages in both orders (the square sums agree when
the maps commute), so the limit is invariant under both maps; joint ergodicity makes it constant, equal
to `∫ f`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- The one-sided maximal average `M f (x) = sup_N N⁻¹ ∑_{k < N} f(T^k x)` of `f ≥ 0`, in `ℝ≥0∞`
(the `N = 0` term is `0`). -/
noncomputable def maxAverage {α : Type*} (T : α → α) (f : α → ℝ≥0∞) (x : α) : ℝ≥0∞ :=
  ⨆ N : ℕ, (N : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range N, f (T^[k] x)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **The maximal ergodic inequality, weak type**:
`t μ{M f > t} ≤ ∫_{M f > t} f`. -/
theorem maxAverage_weakType [IsProbabilityMeasure μ] {T : α → α} (hT : MeasurePreserving T μ μ)
    {f : α → ℝ≥0∞} (hf : Measurable f) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * μ {x | ENNReal.ofReal t < maxAverage T f x} ≤
      ∫⁻ x, {x | ENNReal.ofReal t < maxAverage T f x}.indicator f x ∂μ :=
  maxAvg_weakType hT hf ht

/-- **From weak type to strong type** (integration of
`p 2^p λ^{p-1} dλ`): the weak-type bound
gives `∫ g^p ≤ (p / (p - 1))^p ∫ f^p` for `p > 1`. -/
theorem lintegral_rpow_le_of_weakType [IsProbabilityMeasure μ] {g f : α → ℝ≥0∞} {p : ℝ}
    (hp : 1 < p) (hg : Measurable g) (hf : Measurable f)
    (hweak : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * μ {x | ENNReal.ofReal t < g x} ≤
      ∫⁻ x, {x | ENNReal.ofReal t < g x}.indicator f x ∂μ) :
    ∫⁻ x, g x ^ p ∂μ ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x, f x ^ p ∂μ :=
  lintegral_rpow_le_of_weakType' μ g f p hp hg hf hweak

/-- **Two-sided maximal domination**: for `f ∈ L^r`, `r > 1`, the two-sided
averages of `|f|` along a measure-preserving equivalence are dominated by one function of `L^r`. -/
theorem exists_memLp_twoSided_average_le [IsProbabilityMeasure μ] {T : α ≃ᵐ α}
    (hT : MeasurePreserving T μ μ) {r : ℝ≥0∞} (hr : 1 < r) {f : α → ℝ} (hf : MemLp f r μ) :
    ∃ g : α → ℝ, MemLp g r μ ∧ ∀ᵐ x ∂μ, ∀ N : ℕ,
      (∑ i ∈ Finset.Icc (-(N : ℤ)) N, |f ((T.toEquiv ^ i) x)|) / (2 * N + 1) ≤ g x :=
  exists_memLp_twoSided_average_le' hT hr hf

/-- **Iterated square averages** (Dunford–Zygmund): for measure-preserving equivalences
`T₁, T₂` (not necessarily commuting) and `f ∈ L^r`, `r > 1`, the averages of `f (T₁^i (T₂^j x))`
over `|i|, |j| ≤ N` converge almost everywhere to `E[E[f | 𝓘(T₁)] | 𝓘(T₂)]`. -/
theorem ae_tendsto_squareAverage_condExp_condExp [IsProbabilityMeasure μ] {T₁ T₂ : α ≃ᵐ α}
    (h₁ : MeasurePreserving T₁ μ μ) (h₂ : MeasurePreserving T₂ μ μ) {r : ℝ≥0∞} (hr : 1 < r)
    {f : α → ℝ} (hf : MemLp f r μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => (∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        f ((T₁.toEquiv ^ i) ((T₂.toEquiv ^ j) x))) / (2 * N + 1) ^ 2) atTop
      (𝓝 (μ[μ[f | MeasurableSpace.invariants T₁] | MeasurableSpace.invariants T₂] x)) :=
  ae_tendsto_squareAverage_condExp_condExp' h₁ h₂ hr hf

/-- **Joint ergodicity**: for commuting measure-preserving equivalences whose jointly
invariant measurable sets have measure `0` or `1`, a measurable function invariant almost
everywhere under both maps is almost everywhere constant. -/
theorem exists_ae_eq_const_of_jointlyInvariant [IsProbabilityMeasure μ] {T₁ T₂ : α ≃ᵐ α}
    (h₁ : MeasurePreserving T₁ μ μ) (h₂ : MeasurePreserving T₂ μ μ)
    (hcomm : ∀ x, T₁ (T₂ x) = T₂ (T₁ x))
    (herg : ∀ s : Set α, MeasurableSet s → T₁ ⁻¹' s = s → T₂ ⁻¹' s = s → μ s = 0 ∨ μ s = 1)
    {g : α → ℝ} (hg : Measurable g) (hg₁ : g ∘ T₁ =ᵐ[μ] g) (hg₂ : g ∘ T₂ =ᵐ[μ] g) :
    ∃ c : ℝ, g =ᵐ[μ] fun _ => c :=
  exists_ae_eq_const_of_jointlyInvariant' h₁ h₂ hcomm herg hg hg₁ hg₂

end AhlbergHoffman.A2
