/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import AhlbergHoffman.A2.PartA.StationarityAux

/-!
# The zero-average criterion
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- **The zero-average criterion**: if `S` preserves a probability `Q`, `d ≥ 0` is measurable
and the averages `n⁻¹ ∑_{j<n} d ∘ S^j` tend to `0` almost surely, then `d = 0` almost surely. -/
theorem ae_eq_zero_of_tendsto_average {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {S : α → α} (hS : MeasurePreserving S Q Q) {d : α → ℝ}
    (hd : Measurable d) (hd0 : ∀ a, 0 ≤ d a)
    (havg : ∀ᵐ a ∂Q, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, d (S^[j] a)) atTop
      (𝓝 0)) :
    ∀ᵐ a ∂Q, d a = 0 := by
  let e : α → ℝ := fun a => min (d a) 1
  let F : ℕ → α → ℝ := fun n a =>
    (↑(n + 1) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), e (S^[j] a)
  have he_meas : Measurable e := hd.min measurable_const
  have he_nonneg : ∀ a, 0 ≤ e a := fun a => le_min (hd0 a) zero_le_one
  have he_le_d : ∀ a, e a ≤ d a := fun a => min_le_left _ _
  have he_le_one : ∀ a, e a ≤ 1 := fun a => min_le_right _ _
  have he_bound : ∀ a, |e a| ≤ 1 := by
    intro a
    rw [abs_of_nonneg (he_nonneg a)]
    exact he_le_one a
  have he_int : Integrable e Q := integrable_of_measurable_abs_le_one he_meas he_bound
  have hF_meas : ∀ n, Measurable (F n) := by
    intro n
    change Measurable (fun a => (↑(n + 1) : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (n + 1), e (S^[j] a))
    exact measurable_const.mul <| Finset.measurable_sum _ fun j hj =>
      he_meas.comp (MeasurePreserving.iterate hS j).measurable
  have hF_nonneg_le (n : ℕ) (a : α) :
      0 ≤ F n a ∧ F n a ≤
        (↑(n + 1) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), d (S^[j] a) := by
    have hsum_nonneg :
        0 ≤ ∑ j ∈ Finset.range (n + 1), e (S^[j] a) :=
      Finset.sum_nonneg fun j hj => he_nonneg _
    have hsum_le :
        ∑ j ∈ Finset.range (n + 1), e (S^[j] a) ≤
          ∑ j ∈ Finset.range (n + 1), d (S^[j] a) :=
      Finset.sum_le_sum fun j hj => he_le_d _
    have hinv_nonneg : 0 ≤ (↑(n + 1) : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
    constructor
    · exact mul_nonneg hinv_nonneg hsum_nonneg
    · exact mul_le_mul_of_nonneg_left hsum_le hinv_nonneg
  have hF_le_one (n : ℕ) (a : α) : |F n a| ≤ 1 := by
    have hsum_le :
        ∑ j ∈ Finset.range (n + 1), e (S^[j] a) ≤ (↑(n + 1) : ℝ) := by
      calc
        ∑ j ∈ Finset.range (n + 1), e (S^[j] a) ≤
            ∑ j ∈ Finset.range (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun j hj => he_le_one _
        _ = (↑(n + 1) : ℝ) := by simp
    have hpos : 0 ≤ (↑(n + 1) : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
    rw [abs_of_nonneg (hF_nonneg_le n a).1]
    calc
      F n a ≤ (↑(n + 1) : ℝ)⁻¹ * (↑(n + 1) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le hpos
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    refine Filter.tendsto_atTop.2 fun b => ?_
    filter_upwards [Filter.eventually_ge_atTop b] with n hn
    exact hn.trans (by omega)
  have hF_lim : ∀ᵐ a ∂Q, Tendsto (fun n => F n a) atTop (𝓝 0) := by
    filter_upwards [havg] with a ha
    have hupper : Tendsto
        (fun n : ℕ => (↑(n + 1) : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (n + 1), d (S^[j] a)) atTop (𝓝 0) := by
      convert ha.comp hshift using 1
      ext n
      rfl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun n => (hF_nonneg_le n a).1)
      (Filter.Eventually.of_forall fun n => (hF_nonneg_le n a).2)
  have hcomp_int (j : ℕ) :
      ∫ a, e (S^[j] a) ∂Q = ∫ a, e a ∂Q := by
    have hmp := MeasurePreserving.iterate hS j
    calc
      ∫ a, e (S^[j] a) ∂Q = ∫ a, e a ∂Measure.map (S^[j]) Q :=
        (integral_map hmp.aemeasurable he_meas.aestronglyMeasurable).symm
      _ = ∫ a, e a ∂Q := by rw [hmp.map_eq]
  have hF_int (n : ℕ) : ∫ a, F n a ∂Q = ∫ a, e a ∂Q := by
    have hsum_int :
        ∫ a, ∑ j ∈ Finset.range (n + 1), e (S^[j] a) ∂Q =
          ∑ j ∈ Finset.range (n + 1), ∫ a, e (S^[j] a) ∂Q :=
      integral_finsetSum _ fun j hj =>
        (MeasurePreserving.iterate hS j).integrable_comp_of_integrable he_int
    calc
      ∫ a, F n a ∂Q = (↑(n + 1) : ℝ)⁻¹ *
          ∫ a, ∑ j ∈ Finset.range (n + 1), e (S^[j] a) ∂Q := by
        simp only [F, integral_const_mul]
      _ = (↑(n + 1) : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (n + 1), ∫ a, e (S^[j] a) ∂Q := by rw [hsum_int]
      _ = (↑(n + 1) : ℝ)⁻¹ *
          ((↑(n + 1) : ℝ) * ∫ a, e a ∂Q) := by
        congr 1
        calc
          ∑ j ∈ Finset.range (n + 1), ∫ a, e (S^[j] a) ∂Q =
              ∑ j ∈ Finset.range (n + 1), ∫ a, e a ∂Q :=
            Finset.sum_congr rfl fun j hj => hcomp_int j
          _ = (↑(n + 1) : ℝ) * ∫ a, e a ∂Q := by simp
      _ = ∫ a, e a ∂Q := by
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_mul]
  have hDCT : Tendsto (fun n => ∫ a, F n a ∂Q) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (F := F) (f := fun _ : α => 0)
      (bound := fun _ : α => 1) (fun n => (hF_meas n).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun n => (ae_of_all Q (hF_le_one n)).mono fun a ha => by
        simpa only [Real.norm_eq_abs] using ha) hF_lim
  have hmean_zero : ∫ a, e a ∂Q = 0 := by
    have hmean_conv : Tendsto (fun _ : ℕ => ∫ a, e a ∂Q) atTop (𝓝 0) := by
      simpa only [hF_int] using hDCT
    exact tendsto_nhds_unique (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => ∫ a, e a ∂Q) atTop (𝓝 (∫ a, e a ∂Q))) hmean_conv
  have he_zero : e =ᵐ[Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all Q he_nonneg) he_int).mp hmean_zero
  filter_upwards [he_zero] with a ha
  have hmin : min (d a) 1 = 0 := by simpa [e] using ha
  by_cases hle : d a ≤ 1
  · rw [min_eq_left hle] at hmin
    exact hmin
  · have hlt : 1 < d a := not_le.mp hle
    have hfalse : False := by
      rw [min_eq_right (le_of_lt hlt)] at hmin
      norm_num at hmin
    exact hfalse.elim

end AhlbergHoffman.A2.PartA
