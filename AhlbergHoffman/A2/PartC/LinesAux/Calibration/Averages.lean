/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Dynamics.BirkhoffSum.NormedSpace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Localization of the zero-average implication to an invariant event -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Calibration

theorem tendsto_average_zero_iff {Ω : Type*} (S : Ω → Ω) {d : Ω → ℝ}
    (hd : ∀ w, 0 ≤ d w ∧ d w ≤ 1) (w : Ω) :
    Tendsto (fun n => birkhoffAverage ℝ S d n (S w)) atTop (𝓝 0) ↔
      Tendsto (fun n => birkhoffAverage ℝ S d n w) atTop (𝓝 0) := by
  have hb : Bornology.IsBounded (range d) :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).isBounded.subset
      (by rintro _ ⟨w, rfl⟩; exact hd w)
  have hdiff := tendsto_birkhoffAverage_apply_sub_birkhoffAverage' (𝕜 := ℝ) hb S w
  constructor
  · intro h
    simpa only [sub_zero, sub_sub_cancel] using h.sub hdiff
  · intro h
    simpa only [zero_add, sub_add_cancel] using hdiff.add h

/-- A bounded nonnegative function vanishes almost surely wherever its orbit averages tend
to zero. The supplied zero-average implication is applied to the measurable invariant event. -/
theorem ae_eq_zero_of_tendsto_average {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} (S : Ω → Ω) (hS : Measurable S)
    (hzero : ∀ d : Ω → ℝ, Measurable d → (∀ w, 0 ≤ d w) →
      (∀ᵐ w ∂Q, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, d (S^[j] w)) atTop (𝓝 0)) → ∀ᵐ w ∂Q, d w = 0)
    {d : Ω → ℝ} (hdm : Measurable d) (hd : ∀ w, 0 ≤ d w ∧ d w ≤ 1) :
    ∀ᵐ w ∂Q, Tendsto (fun n => birkhoffAverage ℝ S d n w) atTop (𝓝 0) → d w = 0 := by
  classical
  let E : Set Ω := {w | Tendsto (fun n => birkhoffAverage ℝ S d n w) atTop (𝓝 0)}
  have hEm : MeasurableSet E := by
    apply measurableSet_tendsto_fun _ measurable_const
    intro n
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ => hdm.comp (hS.iterate j))
  have hEinv : ∀ w, S w ∈ E ↔ w ∈ E := tendsto_average_zero_iff S hd
  have hEiter : ∀ n w, S^[n] w ∈ E ↔ w ∈ E := by
    intro n w
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hEinv, ih]
  have havg : ∀ w n, birkhoffAverage ℝ S (E.indicator d) n w =
      if w ∈ E then birkhoffAverage ℝ S d n w else 0 := by
    intro w n
    by_cases hw : w ∈ E <;>
      simp only [birkhoffAverage, birkhoffSum, indicator_apply, hEiter, hw,
        ↓reduceIte, Finset.sum_const_zero, smul_zero]
  have hlim : ∀ᵐ w ∂Q, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ j ∈ Finset.range n, E.indicator d (S^[j] w)) atTop (𝓝 0) := by
    apply ae_of_all
    intro w
    change Tendsto (fun n => birkhoffAverage ℝ S (E.indicator d) n w) atTop (𝓝 0)
    simp_rw [havg]
    by_cases hw : w ∈ E
    · simp only [ite_eq_left hw]
      exact hw
    · simp only [hw, ↓reduceIte]
      exact tendsto_const_nhds
  have hz := hzero (E.indicator d) (hdm.indicator hEm)
    (fun w => indicator_nonneg (fun w _ => (hd w).1) w) hlim
  filter_upwards [hz] with w hw hlim
  exact (indicator_of_mem hlim d).symm.trans hw

end AhlbergHoffman.A2.PartC.Calibration
