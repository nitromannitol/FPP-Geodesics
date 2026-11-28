/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.SparseEvents
public import AhlbergHoffman.Strict.R415.P4.Probability.SparseTailSum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Measurability and finite tail-sum expectation of the sparse maximum -/

public noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.Strict.R415.P4

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
theorem markedCount_cons (I : GridSite → Ω → Bool) (z : GridSite) (l : List GridSite) (ω : Ω) :
    markedCount I (z :: l) ω = (if I z ω = true then 1 else 0) + markedCount I l ω := by
  cases h : I z ω <;> simp [markedCount, h, Nat.add_comm]

theorem measurable_markedCount (I : GridSite → Ω → Bool) (hI : ∀ z, Measurable (I z)) (l : List GridSite) :
    Measurable (markedCount I l) := by
  induction l with
  | nil => exact measurable_const
  | cons z l ih =>
    have heq : markedCount I (z :: l) = fun ω =>
        (if I z ω = true then 1 else 0) + markedCount I l ω := funext (markedCount_cons I z l)
    rw [heq]
    have hm : Measurable (fun ω => if I z ω = true then (1 : ℕ) else 0) :=
      measurable_const.piecewise ((hI z) (measurableSet_singleton true)) measurable_const
    exact hm.add ih

theorem measurable_maximumMarkedCount (I : GridSite → Ω → Bool) (hI : ∀ z, Measurable (I z))
    (S : Finset (List GridSite)) : Measurable (maximumMarkedCount I S) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact measurable_const
  | insert l S hl ih =>
    change Measurable (fun ω => (insert l S).sup (fun l => markedCount I l ω))
    simp only [Finset.sup_insert]
    exact (measurable_markedCount I hI l).sup ih

omit [MeasurableSpace Ω] in
theorem maximumMarkedCount_le (I : GridSite → Ω → Bool) (S : Finset (List GridSite)) {L : ℕ}
    (hnd : ∀ l ∈ S, l.Nodup) (hcost : ∀ l ∈ S, siteVisitLength 0 l ≤ L) (ω : Ω) :
    maximumMarkedCount I S ω ≤ L + 1 := by
  apply Finset.sup_le
  intro l hl
  exact (List.length_filter_le _ _).trans
    ((list_length_le_visitLength_add_one (hnd l hl) 0).trans (Nat.add_le_add_right (hcost l hl) 1))

theorem bounded_nat_expectation (Q : Measure Ω) [IsProbabilityMeasure Q]
    (M : Ω → ℕ) (hM : Measurable M) (D : ℕ) (hD : ∀ ω, M ω ≤ D) :
    (∫ ω, (M ω : ℝ) ∂Q) = ∑ k ∈ range D, Q.real {ω | k + 1 ≤ M ω} := by
  classical
  have hpoint (ω : Ω) : (M ω : ℝ) =
      ∑ k ∈ range D, ({ω | k + 1 ≤ M ω}.indicator (fun _ => (1 : ℝ))) ω := by
    have hfilter : (range D).filter (fun k => k < M ω) = range (M ω) := by
      ext k
      simp only [mem_filter, Finset.mem_range]
      have hcap := hD ω
      omega
    simp only [Set.indicator_apply, mem_ofPred_eq]
    simp_rw [Nat.add_one_le_iff]
    rw [← Finset.sum_filter, hfilter]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  have hsets k : MeasurableSet {ω | k + 1 ≤ M ω} := measurableSet_le measurable_const hM
  calc (∫ ω, (M ω : ℝ) ∂Q)
      = ∫ ω, ∑ k ∈ range D, ({ω | k + 1 ≤ M ω}.indicator (fun _ => (1 : ℝ))) ω ∂Q :=
        integral_congr_ae (ae_of_all _ hpoint)
    _ = ∑ k ∈ range D, ∫ ω, ({ω | k + 1 ≤ M ω}.indicator (fun _ => (1 : ℝ))) ω ∂Q :=
      integral_finsetSum _ (fun k _ => (integrable_const (1 : ℝ)).indicator (hsets k))
    _ = _ := by
      apply sum_congr rfl
      intro k _
      rw [integral_indicator_const _ (hsets k)]
      simp only [smul_eq_mul, mul_one]

end AhlbergHoffman.Strict.R415.P4
