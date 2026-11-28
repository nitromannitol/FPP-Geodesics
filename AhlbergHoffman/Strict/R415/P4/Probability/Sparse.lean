/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.SparseIndependent
public import AhlbergHoffman.Strict.R415.P4.Probability.Masks
public import Mathlib.Data.List.Dedup
import Mathlib.Tactic

/-! # Sparse-path estimates with a fixed partition into independence classes

The estimate holds for every finite
family of lists before any environmental selection, and counts distinct sites.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.Strict.R415.P4

theorem markedCount_sum_masks {Ω : Type*} {q : ℕ} (I : GridSite → Ω → Bool)
    (col : GridSite → Fin q) (l : List GridSite) (ω : Ω) :
    markedCount I l ω = ∑ r : Fin q, markedCount (maskedIndicator I col r) l ω := by
  have hpoint (z : GridSite) :
      (if I z ω = true then (1 : ℕ) else 0) =
        ∑ r : Fin q, if maskedIndicator I col r z ω = true then 1 else 0 := by
    rw [sum_eq_single (col z)]
    · simp only [maskedIndicator, ite_true]
    · intro r _ hr
      have hz : col z ≠ r := Ne.symm hr
      simp only [maskedIndicator, ite_eq_right hz, Bool.false_eq_true, ite_false]
    · intro h
      exact (h (mem_univ _)).elim
  induction l with
  | nil => simp only [markedCount, List.filter_nil, List.length_nil, sum_const_zero]
  | cons z l ih =>
    simp_rw [markedCount_cons]
    rw [ih, hpoint, sum_add_distrib]

theorem maximumMarkedCount_le_sum_masks {Ω : Type*} {q : ℕ} (I : GridSite → Ω → Bool)
    (col : GridSite → Fin q) (S : Finset (List GridSite)) (ω : Ω) :
    maximumMarkedCount I S ω ≤ ∑ r : Fin q, maximumMarkedCount (maskedIndicator I col r) S ω := by
  apply Finset.sup_le
  intro l hl
  rw [markedCount_sum_masks I col l ω]
  exact sum_le_sum (fun r _ => Finset.le_sup (f := fun l => markedCount (maskedIndicator I col r) l ω) hl)

theorem sparse_list_estimate {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (I : GridSite → Ω → Bool)
    (hI : ∀ z, Measurable (I z)) (q : ℕ+) (col : GridSite → Fin (q : ℕ))
    (hind : ∀ r : Fin (q : ℕ), iIndepFun (fun z : {z : GridSite // col z = r} => I z) Q)
    (S : Finset (List GridSite)) {L : ℕ} (hnd : ∀ l ∈ S, l.Nodup)
    (hcost : ∀ l ∈ S, siteVisitLength 0 l ≤ L) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ z, Q {ω | I z ω = true} ≤ ENNReal.ofReal p) :
    Integrable (fun ω => (maximumMarkedCount I S ω : ℝ)) Q ∧
      (∫ ω, (maximumMarkedCount I S ω : ℝ) ∂Q) ≤
        (q : ℝ) * (12 * (3 * Real.exp 1) ^ 2) *
          min ((L + 1 : ℕ) : ℝ)
            (min ((L + 1 : ℕ) * Real.sqrt p) (((L + 1 : ℕ) : ℝ) ^ 2 * p)) := by
  classical
  let C : ℝ := 12 * (3 * Real.exp 1) ^ 2
  let b : ℝ := min ((L + 1 : ℕ) : ℝ)
    (min ((L + 1 : ℕ) * Real.sqrt p) (((L + 1 : ℕ) : ℝ) ^ 2 * p))
  have hK : 1 ≤ 3 * Real.exp 1 := by
    have he := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    linarith only [he]
  have hfield (r : Fin (q : ℕ)) :
      Integrable (fun ω => (maximumMarkedCount (maskedIndicator I col r) S ω : ℝ)) Q ∧
        (∫ ω, (maximumMarkedCount (maskedIndicator I col r) S ω : ℝ) ∂Q) ≤ C * b := by
    have hpr z : Q {ω | maskedIndicator I col r z ω = true} ≤ ENNReal.ofReal p := by
      by_cases hz : col z = r
      · simpa only [maskedIndicator, ite_eq_left hz] using hp z
      · simp only [maskedIndicator, ite_eq_right hz, Bool.false_eq_true, ofPred_false,
          measure_empty, zero_le]
    obtain ⟨hi, hm⟩ := sparse_list_estimate_independent Q (maskedIndicator I col r)
      (measurable_maskedIndicator I hI col r) (maskedIndicator_iIndepFun Q I hI col r (hind r))
      S hnd hcost hp0 hpr
    refine ⟨hi, ?_⟩
    exact sparse_min_comparison (Nat.cast_nonneg (L + 1)) hp0 hK
      (hm.trans (min_le_left _ _)) (hm.trans (min_le_right _ _))
  have hmR : Measurable (fun ω => (maximumMarkedCount I S ω : ℝ)) := by
    simpa only [Function.comp_def] using
      (measurable_of_countable (f := fun m : ℕ => (m : ℝ))).comp (measurable_maximumMarkedCount I hI S)
  have hint : Integrable (fun ω => (maximumMarkedCount I S ω : ℝ)) Q :=
    (integrable_const ((L + 1 : ℕ) : ℝ)).mono' hmR.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.2 (maximumMarkedCount_le I S hnd hcost ω))
  refine ⟨hint, ?_⟩
  calc (∫ ω, (maximumMarkedCount I S ω : ℝ) ∂Q)
      ≤ ∫ ω, ∑ r : Fin (q : ℕ), (maximumMarkedCount (maskedIndicator I col r) S ω : ℝ) ∂Q :=
        integral_mono hint (integrable_finsetSum _ (fun r _ => (hfield r).1)) (fun ω => by
          simpa only [Nat.cast_sum] using (Nat.cast_le.2 (maximumMarkedCount_le_sum_masks I col S ω) :
            (maximumMarkedCount I S ω : ℝ) ≤ (∑ r, maximumMarkedCount (maskedIndicator I col r) S ω : ℕ)))
    _ = ∑ r : Fin (q : ℕ), ∫ ω, (maximumMarkedCount (maskedIndicator I col r) S ω : ℝ) ∂Q :=
      integral_finsetSum _ (fun r _ => (hfield r).1)
    _ ≤ ∑ _ : Fin (q : ℕ), C * b := sum_le_sum (fun r _ => (hfield r).2)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [C, b]; ring

/-- Repeated visits count once (each list is deduplicated). -/
def distinctMaximumMarkedCount {Ω : Type*} (I : GridSite → Ω → Bool)
    (S : Finset (List GridSite)) : Ω → ℕ := maximumMarkedCount I (S.image List.dedup)

theorem sparse_list_estimate_distinct {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (I : GridSite → Ω → Bool)
    (hI : ∀ z, Measurable (I z)) (q : ℕ+) (col : GridSite → Fin (q : ℕ))
    (hind : ∀ r : Fin (q : ℕ), iIndepFun (fun z : {z : GridSite // col z = r} => I z) Q)
    (S : Finset (List GridSite)) {L : ℕ} (hcost : ∀ l ∈ S, siteVisitLength 0 l ≤ L)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : ∀ z, Q {ω | I z ω = true} ≤ ENNReal.ofReal p) :
    Integrable (fun ω => (distinctMaximumMarkedCount I S ω : ℝ)) Q ∧
      (∫ ω, (distinctMaximumMarkedCount I S ω : ℝ) ∂Q) ≤
        (q : ℝ) * (12 * (3 * Real.exp 1) ^ 2) *
          min ((L + 1 : ℕ) : ℝ)
            (min ((L + 1 : ℕ) * Real.sqrt p) (((L + 1 : ℕ) : ℝ) ^ 2 * p)) := by
  apply sparse_list_estimate Q I hI q col hind (S.image List.dedup)
    (fun l hl => ?_) (fun l hl => ?_) hp0 hp
  · obtain ⟨l, _, rfl⟩ := mem_image.1 hl
    exact List.nodup_dedup _
  · obtain ⟨l, hlS, rfl⟩ := mem_image.1 hl
    exact (siteVisitLength_sublist (List.dedup_sublist _) 0).trans (hcost l hlS)

end AhlbergHoffman.Strict.R415.P4
