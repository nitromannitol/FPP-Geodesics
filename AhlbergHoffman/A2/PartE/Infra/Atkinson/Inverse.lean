/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Atkinson.Induced
public import AhlbergHoffman.A2.PartE.Infra.FirstReturn.Measure
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The induced Atkinson recurrence and its first-return inputs for a map with a given inverse

The induced Atkinson recurrence and the first-return constructions it uses (two-sided Poincaré
recurrence, and the first-return maps of the proof that the corner end intervals are empty), stated for an invertible
measure-preserving system `(X, μ, T)` whose inverse `R` is given as a separate map (`LeftInverse R T`,
`RightInverse R T`) rather than as a `MeasurableEquiv`.  Each statement is a bridge to the development for
`T : X ≃ᵐ X` in `Infra/FirstReturn` and `Infra/Atkinson`.

* `exists_twoSided_recurrent_subset_of_inverse`: two-sided Poincaré recurrence.
* `exists_firstReturn_measurePreserving_of_inverse`: the first-return map preserves `μ.restrict U`.
* `ae_tendsto_inducedSum_div_of_inverse`: the induced cocycle has zero average.
* `induced_atkinson_of_inverse`: the induced Atkinson recurrence.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartE

/-! ### The bridge to `MeasurableEquiv` -/

/-- A measure-preserving map with a measure-preserving two-sided inverse is a measurable equivalence. -/
private theorem inverse_exists_measurableEquiv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T R : X → X} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hRT : LeftInverse R T) (hTR : RightInverse R T) : ∃ e : X ≃ᵐ X, ⇑e = T ∧ ⇑e.symm = R :=
  ⟨{ toFun := T
     invFun := R
     left_inv := hRT
     right_inv := hTR
     measurable_toFun := hT.measurable
     measurable_invFun := hR.measurable }, rfl, rfl⟩

/-- On `U`, a function `r` with the first-return properties is the first return time. -/
private theorem inverse_eq_firstReturnTime {X : Type*} [MeasurableSpace X] {T : X → X} {U : Set X} {r : X → ℕ} {x : X}
    (hx : 1 ≤ r x ∧ T^[r x] x ∈ U ∧ ∀ j, 1 ≤ j → j < r x → T^[j] x ∉ U) :
    r x = firstReturnTime T U x := by
  obtain ⟨h1, h2, h3⟩ := hx
  have hex : ∃ n, 0 < n ∧ T^[n] x ∈ U := ⟨r x, h1, h2⟩
  refine le_antisymm ?_ (firstReturnTime_le h1 h2)
  by_contra hlt
  rw [not_le] at hlt
  exact h3 _ (firstReturnTime_pos_iff.2 hex) hlt (firstReturnMap_mem hex)

/-- The conversion between the two shift lemmas for frequent visits. -/
private theorem inverse_frequently_atTop_add {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) (k : ℕ) :
    ∃ᶠ n in atTop, P (n + k) := by
  rw [Filter.frequently_atTop] at h ⊢
  intro a
  obtain ⟨b, hb, hP⟩ := h (a + k)
  exact ⟨b - k, by omega, by simpa [Nat.sub_add_cancel (by omega : k ≤ b)] using hP⟩

private theorem inverse_frequently_atTop_sub {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) (k : ℕ) :
    ∃ᶠ n in atTop, k ≤ n ∧ P (n - k) := by
  rw [Filter.frequently_atTop] at h ⊢
  intro a
  obtain ⟨b, hb, hP⟩ := h a
  exact ⟨b + k, by omega, by omega, by simpa using hP⟩

/-! ### Two-sided recurrence -/

/-- A forward visit to `U` of a point of the recurrent part is again a point of the recurrent part. -/
private theorem inverse_iterate_mem_biRecurrentSet {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X}
    {U : Set X} {x : X} (hx : x ∈ biRecurrentSet e U) {n : ℕ} (hn : e^[n] x ∈ U) :
    e^[n] x ∈ biRecurrentSet e U := by
  refine ⟨hn, ?_, ?_⟩
  · refine (inverse_frequently_atTop_add hx.2.1 n).mono fun m hm => ?_
    rw [← Function.iterate_add_apply]
    exact hm
  · refine (inverse_frequently_atTop_sub hx.2.2 n).mono fun m hm => ?_
    obtain ⟨hkn, hP⟩ := hm
    have : e.symm^[m] (e^[n] x) = e.symm^[m - n] x := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
      rw [Nat.add_sub_cancel_left, add_comm, Function.iterate_add_apply,
        firstReturn_symm_iterate_iterate_self]
    rw [this]
    exact hP

/-- A backward visit to `U` of a point of the recurrent part is again a point of the recurrent part. -/
private theorem inverse_iterate_symm_mem_biRecurrentSet {X : Type*} [MeasurableSpace X]
    {e : X ≃ᵐ X} {U : Set X} {x : X} (hx : x ∈ biRecurrentSet e U) {n : ℕ} (hn : e.symm^[n] x ∈ U) :
    e.symm^[n] x ∈ biRecurrentSet e U := by
  rw [← biRecurrentSet_symm] at hx ⊢
  exact inverse_iterate_mem_biRecurrentSet hx hn

/-- **Two-sided Poincaré recurrence.** For an invertible measure-preserving map `T` (inverse `R`) of a finite measure space, every
measurable set `U` has a measurable subset `U'` of full measure in `U` every point of which returns to `U'`
infinitely often under `T` and under `R`. The argument: Poincaré recurrence for `T` and `R` (both conservative) gives the points of `U` that visit
`U` infinitely often in both directions, and a visit of such a point is again such a point (`R ∘ T = id`). -/
theorem exists_twoSided_recurrent_subset_of_inverse {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T R : X → X} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hRT : LeftInverse R T) (hTR : RightInverse R T) {U : Set X} (hU : MeasurableSet U) :
    ∃ U' ⊆ U, MeasurableSet U' ∧ μ (U \ U') = 0 ∧
      ∀ x ∈ U', (∃ᶠ n in atTop, T^[n] x ∈ U') ∧ (∃ᶠ n in atTop, R^[n] x ∈ U') := by
  obtain ⟨e, rfl, rfl⟩ := inverse_exists_measurableEquiv hT hR hRT hTR
  refine ⟨biRecurrentSet e U, biRecurrentSet_subset e U, measurableSet_biRecurrentSet e hU,
    measure_diff_biRecurrentSet hT hU, fun x hx => ⟨?_, ?_⟩⟩
  · exact hx.2.1.mono fun n hn => inverse_iterate_mem_biRecurrentSet hx hn
  · exact hx.2.2.mono fun n hn => inverse_iterate_symm_mem_biRecurrentSet hx hn

/-! ### The first-return map -/

/-- If every point of `U` returns to `U` under `g`, then it does so infinitely often. -/
private theorem inverse_frequently_of_returns {X : Type*} {g : X → X} {U : Set X}
    (h : ∀ x ∈ U, ∃ k, 1 ≤ k ∧ g^[k] x ∈ U) {x : X} (hx : x ∈ U) :
    ∃ᶠ n in atTop, g^[n] x ∈ U := by
  rw [Filter.frequently_atTop]
  have key : ∀ m : ℕ, ∃ n, m ≤ n ∧ g^[n] x ∈ U := by
    intro m
    induction m with
    | zero => exact ⟨0, le_rfl, hx⟩
    | succ m ih =>
      obtain ⟨n, hmn, hn⟩ := ih
      obtain ⟨k, hk, hkU⟩ := h _ hn
      exact ⟨k + n, by omega, by rwa [Function.iterate_add_apply]⟩
  intro a
  exact key a

/-- The inverse of the induced map sends the recurrent part to itself. -/
private theorem inverse_mapsTo_inducedEquiv_symm {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)
    {U : Set X} (hU : MeasurableSet U) :
    MapsTo (inducedEquiv e hU).symm (biRecurrentSet e U) (biRecurrentSet e U) := fun y hy => by
  rw [inducedEquiv_symm_apply_of_mem e hU hy, ← biRecurrentSet_symm]
  exact firstReturnMap_mem_biRecurrentSet (by rw [biRecurrentSet_symm]; exact hy)

/-- **The first-return map.** Let `T` be an
invertible measure-preserving map (inverse `R`) of a finite measure space and `U` a measurable set every point of
which returns to `U` under `T` and under `R`. Then the first return time `r(x) = min {k ≥ 1 : T^k x ∈ U}` is
realized by a measurable function `r` (equal to it on `U`), and the first-return map `T_U(x) = T^{r(x)} x` maps
`U` bijectively onto `U` and preserves `μ` restricted to `U`. The argument: the first backward return of
`T_U(x)` is `x`, so the backward first-return map inverts `T_U`; disjointness of the excursions
`{T^j x : x ∈ U, 0 ≤ j < r(x)}` and measure preservation of `T` give the invariance of `μ|_U`. -/
theorem exists_firstReturn_measurePreserving_of_inverse {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T R : X → X} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hRT : LeftInverse R T) (hTR : RightInverse R T) {U : Set X} (hU : MeasurableSet U)
    (hret : ∀ x ∈ U, (∃ k, 1 ≤ k ∧ T^[k] x ∈ U) ∧ ∃ k, 1 ≤ k ∧ R^[k] x ∈ U) :
    ∃ r : X → ℕ, Measurable r ∧
      (∀ x ∈ U, 1 ≤ r x ∧ T^[r x] x ∈ U ∧ ∀ j, 1 ≤ j → j < r x → T^[j] x ∉ U) ∧
      Measurable (fun x => T^[r x] x) ∧
      MapsTo (fun x => T^[r x] x) U U ∧ InjOn (fun x => T^[r x] x) U ∧
      SurjOn (fun x => T^[r x] x) U U ∧
      MeasurePreserving (fun x => T^[r x] x) (μ.restrict U) (μ.restrict U) := by
  obtain ⟨e, rfl, rfl⟩ := inverse_exists_measurableEquiv hT hR hRT hTR
  have hUrec : U ⊆ biRecurrentSet e U := fun x hx =>
    ⟨hx, inverse_frequently_of_returns (fun y hy => (hret y hy).1) hx,
      inverse_frequently_of_returns (fun y hy => (hret y hy).2) hx⟩
  have hUeq : biRecurrentSet e U = U := Subset.antisymm (biRecurrentSet_subset e U) hUrec
  have hind : ∀ x ∈ U, inducedEquiv e hU x = e^[firstReturnTime e U x] x := fun x hx =>
    inducedEquiv_apply_of_mem e hU (hUrec hx)
  have hFm : Measurable (fun x => e^[firstReturnTime e U x] x) :=
    measurable_firstReturnMap e.measurable hU
  refine ⟨firstReturnTime e U, measurable_firstReturnTime e.measurable hU, ?_, hFm, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hex : ∃ n, 0 < n ∧ e^[n] x ∈ U := by
      obtain ⟨k, hk, hkU⟩ := (hret x hx).1
      exact ⟨k, hk, hkU⟩
    exact ⟨firstReturnTime_pos_iff.2 hex, firstReturnMap_mem hex,
      fun j hj hjr => iterate_notMem_of_lt_firstReturnTime hj hjr⟩
  · intro x hx
    have := firstReturnMap_mem_biRecurrentSet (hUrec hx)
    rw [hUeq] at this
    exact this
  · intro x hx y hy hxy
    have hxy' : e^[firstReturnTime e U x] x = e^[firstReturnTime e U y] y := hxy
    rw [← hind x hx, ← hind y hy] at hxy'
    exact (inducedEquiv e hU).injective hxy'
  · intro y hy
    have hxU : (inducedEquiv e hU).symm y ∈ U := by
      have := inverse_mapsTo_inducedEquiv_symm e hU (hUrec hy)
      rwa [hUeq] at this
    refine ⟨(inducedEquiv e hU).symm y, hxU, ?_⟩
    show e^[firstReturnTime e U ((inducedEquiv e hU).symm y)] ((inducedEquiv e hU).symm y) = y
    rw [← hind _ hxU]
    exact (inducedEquiv e hU).apply_symm_apply y
  · refine (measurePreserving_inducedEquiv hT hU).congr hFm ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' hU]
    exact Filter.Eventually.of_forall hind

/-! ### Kac's bound -/

/-! ### The counting core for an integrable cocycle -/

/-! ### The induced cocycle has zero average -/

/-- Almost every point of `U` is in the two-sided recurrent part. -/
private theorem inverse_ae_restrict_mem_biRecurrentSet {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {e : X ≃ᵐ X} (hT : MeasurePreserving e μ μ) {U : Set X}
    (hU : MeasurableSet U) : ∀ᵐ x ∂(μ.restrict U), x ∈ biRecurrentSet e U := by
  rw [ae_restrict_iff' hU]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_diff_biRecurrentSet hT hU)] with x hx hxU
  by_contra h
  exact hx ⟨hxU, h⟩

/-- Birkhoff's theorem for a zero-conditional-drift cocycle: `S_n f / n → 0` almost everywhere. -/
private theorem inverse_ae_tendsto_birkhoffSum_div {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ}
    (hf : Integrable f μ) (hf0 : μ[f | MeasurableSpace.invariants T] =ᵐ[μ] 0) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffSum T f n x / n) atTop (𝓝 0) := by
  filter_upwards [AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hT hf, hf0] with x hx hx0
  rw [hx0] at hx
  refine hx.congr fun n => ?_
  rw [birkhoffAverage, smul_eq_mul, div_eq_inv_mul]

/-- The induced Birkhoff sums of `S_{r_U} f` have vanishing averages on `U`. -/
private theorem inverse_ae_restrict_tendsto_induced_div {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {e : X ≃ᵐ X} (hT : MeasurePreserving e μ μ) {f : X → ℝ}
    (hf : Integrable f μ) (hf0 : μ[f | MeasurableSpace.invariants e] =ᵐ[μ] 0) {U : Set X}
    (hU : MeasurableSet U) :
    ∀ᵐ y ∂(μ.restrict U), Tendsto
      (fun k : ℕ => birkhoffSum (inducedEquiv e hU)
        (fun z => birkhoffSum e f (firstReturnTime e U z) z) k y / k) atTop (𝓝 0) := by
  filter_upwards [ae_restrict_of_ae (inverse_ae_tendsto_birkhoffSum_div hT hf hf0),
    inverse_ae_restrict_mem_biRecurrentSet hT hU, ae_tendsto_returnTimeSum_div hT hU]
    with y hy hyr hρ
  have hn : Tendsto (fun k : ℕ => returnTimeSum e U k y) atTop atTop :=
    (strictMono_returnTimeSum hyr).tendsto_atTop
  have h2 := (hy.comp hn).mul hρ
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hnk : (returnTimeSum e U k y : ℝ) ≠ 0 := by
    have : 1 ≤ returnTimeSum e U k y := le_trans hk (le_returnTimeSum hyr k)
    exact_mod_cast (by omega : returnTimeSum e U k y ≠ 0)
  simp only [Function.comp_apply]
  rw [birkhoffSum_inducedEquiv e hU hyr f k]
  field_simp

/-- **The induced cocycle has zero average.** Let `T`
be an invertible measure-preserving map (inverse `R`) of a probability space, `f` integrable with
`E[f | 𝓘_T] = 0` a.e., `U` measurable, and `r` the first return time to `U` (measurable, with first-return map
`T_U` preserving `μ|_U`). Then the induced cocycle `f_U(x) = ∑_{j<r(x)} f(T^j x)` is integrable on `U` and for
a.e. `x ∈ U`, `k⁻¹ ∑_{i<k} f_U(T_U^i x) → 0`. The argument: `∑_{i<k} f_U(T_U^i x) = S_{n_k(x)}(x)` with
`n_k(x) = ∑_{i<k} r(T_U^i x) ≥ k`; Birkhoff gives `n⁻¹ S_n → E[f | 𝓘_T] = 0` and (with Kac) `k⁻¹ n_k → ρ ∈ [1, ∞)`
on `U`. -/
theorem ae_tendsto_inducedSum_div_of_inverse {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T R : X → X} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hRT : LeftInverse R T) (hTR : RightInverse R T) {f : X → ℝ} (hf : Integrable f μ)
    (hf0 : μ[f | MeasurableSpace.invariants T] =ᵐ[μ] 0) {U : Set X} (hU : MeasurableSet U)
    {r : X → ℕ}
    (hfirst : ∀ x ∈ U, 1 ≤ r x ∧ T^[r x] x ∈ U ∧ ∀ j, 1 ≤ j → j < r x → T^[j] x ∉ U)
    (hTU : MeasurePreserving (fun x => T^[r x] x) (μ.restrict U) (μ.restrict U)) :
    Integrable (fun x => ∑ j ∈ Finset.range (r x), f (T^[j] x)) (μ.restrict U) ∧
      ∀ᵐ x ∂μ, x ∈ U → Tendsto (fun k : ℕ => (k : ℝ)⁻¹ *
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (r ((fun y => T^[r y] y)^[i] x)),
          f (T^[j] ((fun y => T^[r y] y)^[i] x))) atTop (𝓝 0) := by
  obtain ⟨e, rfl, rfl⟩ := inverse_exists_measurableEquiv hT hR hRT hTR
  have hrU : ∀ x ∈ U, r x = firstReturnTime e U x := fun x hx =>
    inverse_eq_firstReturnTime (hfirst x hx)
  refine ⟨?_, ?_⟩
  · refine (integrable_birkhoffSum_firstReturnTime hT hU hf).congr ?_
    filter_upwards [ae_restrict_mem hU] with x hx
    show birkhoffSum e f (firstReturnTime e U x) x = ∑ j ∈ Finset.range (r x), f (e^[j] x)
    rw [hrU x hx]
    rfl
  · have hlim := inverse_ae_restrict_tendsto_induced_div hT hf hf0 hU
    have hrec := inverse_ae_restrict_mem_biRecurrentSet hT hU
    rw [ae_restrict_iff' hU] at hlim hrec
    filter_upwards [hlim, hrec] with x hx hxr hxU
    have hxr' := hxr hxU
    have hiter : ∀ i : ℕ, (fun y => e^[r y] y)^[i] x = (inducedEquiv e hU)^[i] x := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        have hz : (inducedEquiv e hU)^[i] x ∈ biRecurrentSet e U :=
          (MapsTo.iterate (mapsTo_inducedEquiv e hU) i) hxr'
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          inducedEquiv_apply_of_mem e hU hz, hrU _ (biRecurrentSet_subset e U hz)]
        rfl
    refine (hx hxU).congr fun k => ?_
    rw [div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz : (inducedEquiv e hU)^[i] x ∈ biRecurrentSet e U :=
      (MapsTo.iterate (mapsTo_inducedEquiv e hU) i) hxr'
    rw [hiter i, hrU _ (biRecurrentSet_subset e U hz)]
    rfl

/-! ### Induced Atkinson recurrence -/

/-- **Induced Atkinson recurrence** for zero-conditional-drift cocycles. Let `(X, μ, T)` be an invertible
probability-preserving system (inverse `R`), `f ∈ L¹(μ)` with `E_μ[f | 𝓘_T] = 0` a.e., where `𝓘_T` is the
σ-algebra of `T`-invariant measurable sets, and `S_n(x) = ∑_{j<n} f(T^j x)`. Then for every measurable `U` and
`ε > 0`, `μ`-a.e. `x ∈ U` satisfies `T^n x ∈ U` and `|S_n(x)| < ε` for infinitely many `n`. The argument: restrict
`U` to its two-sided recurrent full subset (two-sided recurrence), pass to the first-return system (the first-return
map and Kac's bound), whose induced sums `S_k^{(U)}(x) = S_{n_k(x)}(x)` have zero average (the induced cocycle has
zero average), and apply the counting core for an integrable cocycle to it. -/
theorem induced_atkinson_of_inverse {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T R : X → X} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hRT : LeftInverse R T) (hTR : RightInverse R T) {f : X → ℝ} (hf : Integrable f μ)
    (hf0 : μ[f | MeasurableSpace.invariants T] =ᵐ[μ] 0) {U : Set X} (hU : MeasurableSet U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, x ∈ U → ∃ᶠ n in atTop, T^[n] x ∈ U ∧ |∑ j ∈ Finset.range n, f (T^[j] x)| < ε := by
  obtain ⟨e, rfl, rfl⟩ := inverse_exists_measurableEquiv hT hR hRT hTR
  exact ae_frequently_mem_and_abs_birkhoffSum_lt hT hf hf0 hU hε

end AhlbergHoffman.A2.PartE
