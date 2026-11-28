/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Atkinson.Core
public import AhlbergHoffman.A2.PartE.Infra.FirstReturn.Measure

/-!
# The induced Atkinson recurrence

For an invertible probability-preserving system `(X, μ, T)` and an integrable `f` with zero conditional
expectation on the invariant σ-algebra, almost every point of a measurable set `U` returns to `U`
infinitely often at times `n` with `|S_n f| < ε`.

* `ae_frequently_mem_and_abs_birkhoffSum_lt`: the statement.

The proof passes to the first return map `R` of `T` on `U` (restricted measure `μ.restrict U`), whose
Birkhoff sums of `F = S_{r_U} f` at time `k` are the Birkhoff sums `S_{n_k} f` of `f` along the return times
`n_k`.  Since `n_k → ∞` and `n_k / k` converges almost everywhere, Birkhoff's theorem for `T` gives
`S_k^{(U)} / k = (S_{n_k} / n_k) (n_k / k) → 0`, and the Atkinson counting core
`ae_frequently_abs_birkhoffSum_lt_of_tendsto_div` applies to `(R, F)`.  A measurable representative of `f` is used for `F`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartE

/-! ### Birkhoff sums of a measurable function over one return -/

private theorem atkinsonInduced_measurable_birkhoffSum_firstReturnTime {X : Type*}
    [MeasurableSpace X] {T : X ≃ᵐ X} {U : Set X} (hU : MeasurableSet U) {f : X → ℝ}
    (hf : Measurable f) :
    Measurable fun x => birkhoffSum T f (firstReturnTime T U x) x := by
  have h1 : Measurable fun p : X × ℕ => birkhoffSum T f p.2 p.1 :=
    measurable_from_prod_countable_left fun n => by
      show Measurable fun x => ∑ j ∈ Finset.range n, f (T^[j] x)
      exact Finset.measurable_sum _ fun j _ => hf.comp (T.measurable.iterate j)
  exact h1.comp (measurable_id.prodMk (measurable_firstReturnTime T.measurable hU))

/-! ### Almost sure recurrence on `U` -/

private theorem atkinsonInduced_ae_restrict_mem_biRecurrentSet {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {U : Set X}
    (hU : MeasurableSet U) : ∀ᵐ x ∂(μ.restrict U), x ∈ biRecurrentSet T U := by
  rw [ae_restrict_iff' hU]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_diff_biRecurrentSet hT hU)] with x hx hxU
  by_contra h
  exact hx ⟨hxU, h⟩

/-! ### The measurable case -/

/-- Birkhoff's theorem for a zero-conditional-drift cocycle: `S_n f / n → 0` almost everywhere. -/
private theorem atkinsonInduced_ae_tendsto_birkhoffSum_div {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {f : X → ℝ}
    (hf : Integrable f μ) (hf0 : μ[f | MeasurableSpace.invariants T] =ᵐ[μ] 0) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffSum T f n x / n) atTop (𝓝 0) := by
  filter_upwards [AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hT hf, hf0] with x hx hx0
  rw [hx0] at hx
  refine hx.congr fun n => ?_
  rw [birkhoffAverage, smul_eq_mul, div_eq_inv_mul]

/-- The induced Atkinson recurrence for a measurable `f`, on `μ.restrict U`. -/
private theorem atkinsonInduced_ae_restrict_of_measurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hfm : Measurable f) (hf : Integrable f μ)
    (hf0 : μ[f | MeasurableSpace.invariants T] =ᵐ[μ] 0) {U : Set X} (hU : MeasurableSet U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(μ.restrict U), ∃ᶠ n in atTop, T^[n] x ∈ U ∧ |birkhoffSum T f n x| < ε := by
  have hR := measurePreserving_inducedEquiv hT hU
  have hlim : ∀ᵐ y ∂(μ.restrict U), Tendsto
      (fun k : ℕ => birkhoffSum (inducedEquiv T hU)
        (fun z => birkhoffSum T f (firstReturnTime T U z) z) k y / k) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (atkinsonInduced_ae_tendsto_birkhoffSum_div hT hf hf0),
      atkinsonInduced_ae_restrict_mem_biRecurrentSet hT hU, ae_tendsto_returnTimeSum_div hT hU]
      with y hy hyr hρ
    have hn : Tendsto (fun k : ℕ => returnTimeSum T U k y) atTop atTop :=
      (strictMono_returnTimeSum hyr).tendsto_atTop
    have h1 := hy.comp hn
    have h2 := h1.mul hρ
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hnk : (returnTimeSum T U k y : ℝ) ≠ 0 := by
      have := le_returnTimeSum hyr k
      have : 1 ≤ returnTimeSum T U k y := le_trans hk this
      exact_mod_cast (by omega : returnTimeSum T U k y ≠ 0)
    simp only [Function.comp_apply]
    rw [birkhoffSum_inducedEquiv T hU hyr f k]
    field_simp
  have hcore := ae_frequently_abs_birkhoffSum_lt_of_tendsto_div hR
    (atkinsonInduced_measurable_birkhoffSum_firstReturnTime hU hfm) hlim hε
  filter_upwards [hcore, atkinsonInduced_ae_restrict_mem_biRecurrentSet hT hU] with y hy hyr
  rw [Filter.frequently_atTop] at hy ⊢
  intro N
  obtain ⟨k, hk, hlt⟩ := hy N
  refine ⟨returnTimeSum T U k y, le_trans hk (le_returnTimeSum hyr k), ?_, ?_⟩
  · rw [← iterate_inducedEquiv T hU hyr k]
    exact biRecurrentSet_subset T U
      ((MapsTo.iterate (mapsTo_inducedEquiv T hU) k) hyr)
  · rwa [birkhoffSum_inducedEquiv T hU hyr f k] at hlt

/-! ### The induced Atkinson recurrence -/

theorem ae_frequently_mem_and_abs_birkhoffSum_lt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Integrable f μ) (hf0 : μ[f | MeasurableSpace.invariants T] =ᵐ[μ] 0)
    {U : Set X} (hU : MeasurableSet U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, x ∈ U → ∃ᶠ n in atTop, T^[n] x ∈ U ∧ |birkhoffSum T f n x| < ε := by
  have hfg := hf.aestronglyMeasurable.ae_eq_mk
  have hf'm : Measurable (hf.aestronglyMeasurable.mk f) :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf'i : Integrable (hf.aestronglyMeasurable.mk f) μ := hf.congr hfg
  have hf'0 : μ[hf.aestronglyMeasurable.mk f | MeasurableSpace.invariants T] =ᵐ[μ] 0 :=
    (condExp_congr_ae hfg.symm).trans hf0
  have hmain := atkinsonInduced_ae_restrict_of_measurable hT hf'm hf'i hf'0 hU hε
  have hae : ∀ᵐ x ∂μ, ∀ j, f (T^[j] x) = hf.aestronglyMeasurable.mk f (T^[j] x) :=
    ae_all_iff.2 fun j => (hT.iterate j).quasiMeasurePreserving.ae_eq_comp hfg
  rw [ae_restrict_iff' hU] at hmain
  filter_upwards [hmain, hae] with x hx hxe hxU
  refine (hx hxU).mono fun n hn => ⟨hn.1, ?_⟩
  have hsum : birkhoffSum T f n x = birkhoffSum T (hf.aestronglyMeasurable.mk f) n x :=
    Finset.sum_congr rfl fun j _ => hxe j
  rw [hsum]
  exact hn.2

end AhlbergHoffman.A2.PartE
