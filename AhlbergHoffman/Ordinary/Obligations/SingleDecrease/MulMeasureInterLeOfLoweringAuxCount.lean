/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.R413.Chunk.Path
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.HeavyEdges
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MapUpdateProdEq
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MulLeTsumMeasureMemUpdate
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Set.Card

/-!
# Helpers for the inequality (9.1): the upper and the lower count

Source: Part I, Section 9.

Let `S n ω` be the sum over the bonds `e ∉ Λ` of the probability `F {s | e ∈ D n (update ω e s)}` that `e` lies in
`D n` after replacing its weight by a fresh draw of `F`.

* `lintegral_resampleSum_le`: the upper count `∫_C S n dP ≤ k n P(C \ A)`;
* `ae_exists_lower_count`: the pathwise lower count, for almost every `ω ∈ A`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.MulMeasureInterLeOfLoweringAux

/-- A sum of indicators of a predicate is the cardinality of its support. -/
theorem tsum_ite_one_eq_encard {α : Type*} (p : α → Prop) [DecidablePred p] :
    ∑' a, (if p a then (1 : ℝ≥0∞) else 0) = ({a | p a}.encard : ℝ≥0∞) := by
  rw [← ENNReal.tsum_set_one, tsum_subtype {a | p a} (fun _ => (1 : ℝ≥0∞))]
  simp [Set.indicator]

/-- The sum over the bonds outside `Λ` of the probability that the bond lies in `D n` after replacing its weight by a
fresh draw of `F`. -/
noncomputable def resampleSum (F : Measure ℝ≥0) (D : ℕ → Config → Set Edge) (Λ : Finset Edge) (n : ℕ)
    (ω : Config) : ℝ≥0∞ :=
  ∑' e : Edge, if e ∈ Λ then 0 else F {s | e ∈ D n (Function.update ω e s)}

/-- Measurability of the probability that a fixed bond lies in `D n` after resampling its weight. -/
theorem measurable_measure_update_mem {F : Measure ℝ≥0} [IsProbabilityMeasure F] {D : ℕ → Config → Set Edge}
    (hDm : ∀ n e, MeasurableSet {ω | e ∈ D n ω}) (n : ℕ) (e : Edge) :
    Measurable fun ω : Config => F {s | e ∈ D n (Function.update ω e s)} := by
  have hmeas : Measurable (fun p : Config × ℝ≥0 => Function.update p.1 e p.2) := measurable_update'
  exact measurable_measure_prodMk_left (ν := F) (hmeas (hDm n e))

/-- The integral over a cylinder `C` of the probability that the bond `e ∉ Λ` lies in `D n` after resampling is the
probability of `C ∩ {e ∈ D n}`: the output of the resampling has the law `P` and lies in `C` iff the input does. -/
theorem lintegral_measure_update_mem {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) {D : ℕ → Config → Set Edge}
    (hDm : ∀ n e, MeasurableSet {ω | e ∈ D n ω}) {C : Set Config} (hC : MeasurableSet C) {Λ : Finset Edge}
    (hCΛ : ∀ ω ω' : Config, (∀ e ∈ Λ, ω e = ω' e) → (ω ∈ C ↔ ω' ∈ C)) (n : ℕ) {e : Edge} (he : e ∉ Λ) :
    ∫⁻ ω in C, F {s | e ∈ D n (Function.update ω e s)} ∂P = P (C ∩ {ω | e ∈ D n ω}) := by
  have hmeas : Measurable (fun p : Config × ℝ≥0 => Function.update p.1 e p.2) := measurable_update'
  have hset : MeasurableSet (C ∩ {ω | e ∈ D n ω}) := hC.inter (hDm n e)
  have h1 : P (C ∩ {ω | e ∈ D n ω}) =
      (P.prod F) ((fun p : Config × ℝ≥0 => Function.update p.1 e p.2) ⁻¹' (C ∩ {ω | e ∈ D n ω})) := by
    rw [← Measure.map_apply hmeas hset, map_update_prod_eq P F hPF e]
  rw [h1, Measure.prod_apply (hmeas hset), ← lintegral_indicator hC]
  refine lintegral_congr fun ω => ?_
  by_cases hω : ω ∈ C
  · have hpre : Prod.mk ω ⁻¹' ((fun p : Config × ℝ≥0 => Function.update p.1 e p.2) ⁻¹'
        (C ∩ {ω | e ∈ D n ω})) = {s | e ∈ D n (Function.update ω e s)} := by
      ext s
      have hmem : Function.update ω e s ∈ C := by
        refine (hCΛ ω _ fun e' he' => ?_).1 hω
        have : e' ≠ e := fun h => he (h ▸ he')
        rw [Function.update_of_ne this]
      simp [hmem]
    rw [hpre, Set.indicator_of_mem hω]
  · have hpre : Prod.mk ω ⁻¹' ((fun p : Config × ℝ≥0 => Function.update p.1 e p.2) ⁻¹'
        (C ∩ {ω | e ∈ D n ω})) = ∅ := by
      ext s
      have hmem : Function.update ω e s ∉ C := by
        intro hmem
        refine hω ((hCΛ ω _ fun e' he' => ?_).2 hmem)
        have : e' ≠ e := fun h => he (h ▸ he')
        rw [Function.update_of_ne this]
      simp [hmem]
    rw [hpre, measure_empty, Set.indicator_of_notMem hω]

/-- The sum `S n` is measurable in the configuration. -/
theorem measurable_resampleSum {F : Measure ℝ≥0} [IsProbabilityMeasure F] {D : ℕ → Config → Set Edge}
    (hDm : ∀ n e, MeasurableSet {ω | e ∈ D n ω}) (Λ : Finset Edge) (n : ℕ) :
    Measurable (resampleSum F D Λ n) := by
  unfold resampleSum
  refine Measurable.tsum fun e => ?_
  by_cases he : e ∈ Λ
  · simp only [he, ↓reduceIte]; exact measurable_const
  · simp only [he, ↓reduceIte]; exact measurable_measure_update_mem hDm n e

open Classical in
/-- The integral over `C` of the indicator of `{e ∈ D n}` is the measure of `C ∩ {e ∈ D n}`. -/
theorem lintegral_ite_mem_eq {P : Measure Config} {D : ℕ → Config → Set Edge}
    (hDm : ∀ n e, MeasurableSet {ω | e ∈ D n ω}) {C : Set Config} (n : ℕ) (e : Edge) :
    ∫⁻ ω in C, (if e ∈ D n ω then (1 : ℝ≥0∞) else 0) ∂P = P (C ∩ {ω | e ∈ D n ω}) := by
  have : (fun ω : Config => if e ∈ D n ω then (1 : ℝ≥0∞) else 0) =
      {ω | e ∈ D n ω}.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext ω; simp [Set.indicator]
  rw [this, lintegral_indicator_const (hDm n e), Measure.restrict_apply (hDm n e), Set.inter_comm]
  simp

/-- **The upper count.** `∫_C S n dP ≤ k n P(C \ A)`. -/
theorem lintegral_resampleSum_le {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) {A : Set Config} (hA : MeasurableSet A) {k : ℕ}
    {D : ℕ → Config → Set Edge} (hDm : ∀ n e, MeasurableSet {ω | e ∈ D n ω})
    (hDcard : ∀ n ω, (D n ω).encard ≤ k * n) (hDA : ∀ n, ∀ ω ∈ A, D n ω = ∅) {C : Set Config}
    (hC : MeasurableSet C) {Λ : Finset Edge}
    (hCΛ : ∀ ω ω' : Config, (∀ e ∈ Λ, ω e = ω' e) → (ω ∈ C ↔ ω' ∈ C)) (n : ℕ) :
    ∫⁻ ω in C, resampleSum F D Λ n ω ∂P ≤ ((k * n : ℕ) : ℝ≥0∞) * P (C \ A) := by
  classical
  have hmeas_term : ∀ e : Edge, Measurable fun ω : Config =>
      (if e ∈ Λ then (0 : ℝ≥0∞) else F {s | e ∈ D n (Function.update ω e s)}) := fun e => by
    by_cases he : e ∈ Λ
    · simp only [he, ↓reduceIte]; exact measurable_const
    · simp only [he, ↓reduceIte]; exact measurable_measure_update_mem hDm n e
  have hmeas_ind : ∀ e : Edge, Measurable fun ω : Config => (if e ∈ D n ω then (1 : ℝ≥0∞) else 0) :=
    fun e => Measurable.ite (hDm n e) measurable_const measurable_const
  unfold resampleSum
  rw [lintegral_tsum fun e => (hmeas_term e).aemeasurable.restrict]
  calc ∑' e : Edge, ∫⁻ ω in C, (if e ∈ Λ then (0 : ℝ≥0∞) else F {s | e ∈ D n (Function.update ω e s)}) ∂P
      ≤ ∑' e : Edge, ∫⁻ ω in C, (if e ∈ D n ω then (1 : ℝ≥0∞) else 0) ∂P := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        by_cases he : e ∈ Λ
        · simp [he]
        · simp only [he, ↓reduceIte]
          rw [lintegral_measure_update_mem hPF hDm hC hCΛ n he]
          exact (lintegral_ite_mem_eq hDm n e).ge
    _ = ∫⁻ ω in C, ∑' e : Edge, (if e ∈ D n ω then (1 : ℝ≥0∞) else 0) ∂P :=
        (lintegral_tsum fun e => (hmeas_ind e).aemeasurable.restrict).symm
    _ = ∫⁻ ω in C, (((D n ω).encard : ℕ∞) : ℝ≥0∞) ∂P := by
        refine lintegral_congr fun ω => ?_
        exact tsum_ite_one_eq_encard (fun e => e ∈ D n ω)
    _ ≤ ∫⁻ ω in C, Aᶜ.indicator (fun _ => ((k * n : ℕ) : ℝ≥0∞)) ω ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ A
        · simp [hDA n ω hω, hω]
        · simp only [Set.indicator_of_mem (Set.mem_compl hω)]
          have := hDcard n ω
          calc (((D n ω).encard : ℕ∞) : ℝ≥0∞) ≤ (((k * n : ℕ) : ℕ∞) : ℝ≥0∞) := by
                exact ENat.toENNReal_le.2 (by simpa using this)
            _ = ((k * n : ℕ) : ℝ≥0∞) := by simp
    _ = ((k * n : ℕ) : ℝ≥0∞) * P (C \ A) := by
        rw [lintegral_indicator_const hA.compl, Measure.restrict_apply hA.compl, Set.sdiff_eq, Set.inter_comm]

/-- **The pathwise lower count.** For almost every `ω ∈ A` there are `i₀ N` such that for `n ≥ N` the sum `S n ω` is at
least `F [0, l] (n/2 - i₀ - |Λ|)`: a witnessing ray exists by `hray`, and at the root `a` more than half of its first `n`
edges are heavy for `n ≥ N`. No measurable choice of the ray is needed. -/
theorem ae_exists_lower_count {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (l h : ℝ≥0) (hh : F (Set.Iic h) < 1 / 64) (a : ℤ × ℤ)
    {A : Set Config} {D : ℕ → Config → Set Edge}
    (hray : ∀ᵐ ω ∂P, ω ∈ A → ∃ g ∈ rays ω a, Function.Injective g ∧ ∃ i₀ : ℕ, ∀ n i : ℕ, i₀ ≤ i → i < n →
      h < ω (R413.toEdge (g i) (g (i + 1))) →
      ∀ᵐ s ∂(ProbabilityTheory.cond F (Set.Iic l)),
        R413.toEdge (g i) (g (i + 1)) ∈ D n (Function.update ω (R413.toEdge (g i) (g (i + 1))) s))
    (Λ : Finset Edge) :
    ∀ᵐ ω ∂P, ω ∈ A → ∃ i₀ N : ℕ, ∀ n, N ≤ n →
      F (Set.Iic l) * ((n / 2 - i₀ - Λ.card : ℕ) : ℝ≥0∞) ≤ resampleSum F D Λ n ω := by
  filter_upwards [ae_heavy_edges P F hPF h hh, hray] with ω hheavy hr hωA
  obtain ⟨g, hg, hinj, i₀, hi₀⟩ := hr hωA
  obtain ⟨N, hN⟩ := hheavy a
  obtain ⟨hg0, hadj, -⟩ := hg
  refine ⟨i₀, N, fun n hn => ?_⟩
  exact mul_le_tsum_measure_mem_update F l h ω g hadj hinj i₀ N
    (fun n hn => hN n hn g hg0 (fun k _ => hadj k) (fun i _ j _ hij => hinj hij)) D Λ hi₀ n hn

end AhlbergHoffman.Ordinary.MulMeasureInterLeOfLoweringAux
