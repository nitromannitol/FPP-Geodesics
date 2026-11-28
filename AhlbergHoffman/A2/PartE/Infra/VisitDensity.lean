/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Ergodic.Birkhoff

/-!
# Positive visit density of a set of positive measure

Generic ergodic input behind the interior-graph proposition: a measure-preserving map of a
probability space visits a set `A` of positive measure with positive lower density, on an event of
positive probability.  The visit count of `A` before time `N` is the
Birkhoff sum of the indicator of `A`.

* `exists_pos_measure_eventually_visit_density`: for some `δ > 0` the event
  `{χ | δ N ≤ #visits before N for all large N}` is measurable and has positive probability.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartE

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

/-- The set where `δ N ≤ visit count` for all `N ≥ N₀`. -/
private def visitDensityFrom (S : X → X) (A : Set X) (δ : ℝ) (N₀ : ℕ) : Set X :=
  {χ | ∀ N : ℕ, N₀ ≤ N → δ * N ≤ birkhoffSum S (A.indicator fun _ => (1 : ℝ)) N χ}

private theorem visitDensityFrom_measurableSet {S : X → X} (hS : Measurable S) {A : Set X}
    (hA : MeasurableSet A) (δ : ℝ) (N₀ : ℕ) : MeasurableSet (visitDensityFrom S A δ N₀) := by
  have hf : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hset : visitDensityFrom S A δ N₀ =
      ⋂ N : ℕ, ⋂ (_ : N₀ ≤ N), {χ | δ * N ≤ birkhoffSum S (A.indicator fun _ => (1 : ℝ)) N χ} := by
    ext χ
    simp [visitDensityFrom]
  rw [hset]
  exact MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (measurable_birkhoffSum hS hf N)

omit [MeasurableSpace X] in
private theorem eventually_visitDensity_eq_iUnion (S : X → X) (A : Set X) (δ : ℝ) :
    {χ | ∀ᶠ N : ℕ in atTop, δ * N ≤ birkhoffSum S (A.indicator fun _ => (1 : ℝ)) N χ} =
      ⋃ N₀ : ℕ, visitDensityFrom S A δ N₀ := by
  ext χ
  simp [visitDensityFrom, Filter.eventually_atTop]

/-- Core statement: some `δ > 0` makes the eventual visit-density event of positive probability. -/
private theorem visitDensity_exists_pos {S : X → X} (hS : MeasurePreserving S P P) {A : Set X}
    (hA : MeasurableSet A) (hpos : 0 < P A) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < P {χ | ∀ᶠ N : ℕ in atTop,
        δ * N ≤ birkhoffSum S (A.indicator fun _ => (1 : ℝ)) N χ} := by
  set f : X → ℝ := A.indicator fun _ => (1 : ℝ) with hfdef
  have hfi : Integrable f P := (integrable_const (1 : ℝ)).indicator hA
  set g : X → ℝ := P[f | MeasurableSpace.invariants S] with hgdef
  have hgm : Measurable g := AhlbergHoffman.measurable_condExp_invariants (μ := P) (T := S) f
  -- the conditional expectation has positive integral
  have hint : ∫ χ, g χ ∂P = (P A).toReal := by
    rw [hgdef, integral_condExp (MeasurableSpace.invariants_le S), hfdef,
      integral_indicator_const _ hA]
    simp [measureReal_def]
  have hPApos : 0 < (P A).toReal :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top P A)
  -- some level set `{g > 1/(k+1)}` has positive measure
  have hgpos : 0 < P {χ | 0 < g χ} := by
    by_contra hcon
    have hnull : P {χ | 0 < g χ} = 0 := le_antisymm (not_lt.mp hcon) bot_le
    have hle : ∀ᵐ χ ∂P, g χ ≤ 0 := by
      rw [ae_iff]
      simpa using hnull
    have := integral_nonpos_of_ae hle
    linarith
  have hk : ∃ k : ℕ, 0 < P {χ | 1 / ((k : ℝ) + 1) < g χ} := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ k : ℕ, P {χ | 1 / ((k : ℝ) + 1) < g χ} = 0 := fun k =>
      le_antisymm (hcon k) bot_le
    have hsub : {χ | 0 < g χ} ⊆ ⋃ k : ℕ, {χ | 1 / ((k : ℝ) + 1) < g χ} := by
      intro χ hχ
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < g χ from hχ)
      exact mem_iUnion.2 ⟨k, hk⟩
    have : P {χ | 0 < g χ} = 0 :=
      measure_mono_null hsub (measure_iUnion_null hall)
    exact hgpos.ne' this
  obtain ⟨k, hk⟩ := hk
  refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
  set δ : ℝ := 1 / ((k : ℝ) + 1) with hδdef
  have hδpos : 0 < δ := by positivity
  have hbirk := AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hS hfi
  by_contra hcon
  have hnull : P {χ | ∀ᶠ N : ℕ in atTop,
      δ * N ≤ birkhoffSum S (A.indicator fun _ => (1 : ℝ)) N χ} = 0 :=
    le_antisymm (not_lt.mp hcon) bot_le
  have hae : ∀ᵐ χ ∂P, g χ ≤ δ := by
    have hn : ∀ᵐ χ ∂P, χ ∉ {χ | ∀ᶠ N : ℕ in atTop,
        δ * N ≤ birkhoffSum S (A.indicator fun _ => (1 : ℝ)) N χ} := by
      rw [ae_iff]
      simpa using hnull
    filter_upwards [hbirk, hn] with χ hχ hχn
    by_contra hgt
    push Not at hgt
    apply hχn
    have hev : ∀ᶠ N : ℕ in atTop, δ < birkhoffAverage ℝ S f N χ :=
      hχ.eventually (lt_mem_nhds hgt)
    filter_upwards [hev, eventually_gt_atTop 0] with N hN hN0
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
    have hdef : birkhoffAverage ℝ S f N χ = (N : ℝ)⁻¹ * birkhoffSum S f N χ := by
      simp [birkhoffAverage]
    rw [hdef] at hN
    have h2 : δ * N < birkhoffSum S f N χ := by
      have h3 : δ * N < (N : ℝ)⁻¹ * birkhoffSum S f N χ * N := mul_lt_mul_of_pos_right hN hNpos
      have h4 : (N : ℝ)⁻¹ * birkhoffSum S f N χ * N = birkhoffSum S f N χ := by
        field_simp
      linarith
    exact h2.le
  have : P {χ | δ < g χ} = 0 := by
    rw [ae_iff] at hae
    simpa using hae
  exact hk.ne' this

/-- **Positive visit density on a positive-probability event.**  If `A` has positive measure, then for
some `δ > 0` the event that the visit count of `A` before time `N` is at least `δ N` for all large `N`
is measurable and has positive probability. -/
theorem exists_pos_measure_eventually_visit_density {S : X → X} (hS : MeasurePreserving S P P)
    {A : Set X} (hA : MeasurableSet A) (hpos : 0 < P A) :
    ∃ δ : ℝ, 0 < δ ∧ MeasurableSet {χ | ∀ᶠ N : ℕ in atTop,
        δ * N ≤ birkhoffSum S (A.indicator fun _ => (1 : ℝ)) N χ} ∧
      0 < P {χ | ∀ᶠ N : ℕ in atTop,
        δ * N ≤ birkhoffSum S (A.indicator fun _ => (1 : ℝ)) N χ} := by
  obtain ⟨δ, hδ, hP⟩ := visitDensity_exists_pos hS hA hpos
  refine ⟨δ, hδ, ?_, hP⟩
  rw [eventually_visitDensity_eq_iUnion]
  exact MeasurableSet.iUnion fun N₀ => visitDensityFrom_measurableSet hS.measurable hA δ N₀

end AhlbergHoffman.A2.PartE
