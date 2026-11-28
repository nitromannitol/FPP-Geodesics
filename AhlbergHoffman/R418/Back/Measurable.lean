/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Back.Anc
public import AhlbergHoffman.Infra.MassTransport

/-!
# The finite-ancestry lemma, measurability

For a random successor map `succ : Ω → ℤ × ℤ → ℤ × ℤ` with `ω ↦ succ ω x` measurable for every
`x`, the events "`x` has infinitely many ancestors" and "`x` is a last visit to the line
`{s = N}` of a vertex with infinitely many ancestors" are measurable.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AhlbergHoffman.R418.Back

/-- A sum of indicators of a predicate is the cardinality of its support. -/
theorem tsum_ite_one_eq_encard {α : Type*} (p : α → Prop) [DecidablePred p] :
    ∑' a, (if p a then (1 : ℝ≥0∞) else 0) = ({a | p a}.encard : ℝ≥0∞) := by
  rw [← ENNReal.tsum_set_one, tsum_subtype {a | p a} (fun _ => (1 : ℝ≥0∞))]
  simp [Set.indicator]

variable {Ω : Type*} [MeasurableSpace Ω] {succ : Ω → ℤ × ℤ → ℤ × ℤ}

theorem measurable_iterate (hsm : ∀ x, Measurable fun ω => succ ω x) (n : ℕ) (x : ℤ × ℤ) :
    Measurable fun ω => (succ ω)^[n] x := by
  have hU : Measurable fun p : Ω × (ℤ × ℤ) => succ p.1 p.2 :=
    measurable_from_prod_countable_left hsm
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have : (fun ω => (succ ω)^[n + 1] x) = fun ω => succ ω ((succ ω)^[n] x) := by
      funext ω; rw [Function.iterate_succ_apply']
    rw [this]
    exact hU.comp (measurable_id.prodMk ih)

theorem measurableSet_mem_anc (hsm : ∀ x, Measurable fun ω => succ ω x) (v z : ℤ × ℤ) :
    MeasurableSet {ω | z ∈ anc (succ ω) v} := by
  have : {ω | z ∈ anc (succ ω) v} = ⋃ n : ℕ, {ω | (succ ω)^[n] z = v} := by
    ext ω; simp [anc]
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_eq_fun (measurable_iterate hsm n z)
    measurable_const

theorem measurableSet_mem_infAnc (hsm : ∀ x, Measurable fun ω => succ ω x) (v : ℤ × ℤ) :
    MeasurableSet {ω | v ∈ infAnc (succ ω)} := by
  classical
  have hmeas : Measurable fun ω => ∑' z, (if z ∈ anc (succ ω) v then (1 : ℝ≥0∞) else 0) :=
    Measurable.tsum fun z =>
      Measurable.ite (measurableSet_mem_anc hsm v z) measurable_const measurable_const
  have : {ω | v ∈ infAnc (succ ω)} =
      {ω | ∑' z, (if z ∈ anc (succ ω) v then (1 : ℝ≥0∞) else 0) = ⊤} := by
    ext ω
    simp only [Set.mem_ofPred_eq, infAnc]
    rw [tsum_ite_one_eq_encard (fun z => z ∈ anc (succ ω) v)]
    simp [Set.encard_eq_top_iff]
  rw [this]
  exact hmeas (measurableSet_singleton ⊤)

theorem measurableSet_lastVisit (hsm : ∀ x, Measurable fun ω => succ ω x) (N : ℤ)
    (x : ℤ × ℤ) : MeasurableSet {ω | x ∈ lastVisit (succ ω) N} := by
  have : {ω | x ∈ lastVisit (succ ω) N} = {ω | x.1 = N} ∩ ({ω | x ∈ infAnc (succ ω)} ∩
      ⋂ k : ℕ, ⋂ (_ : 1 ≤ k), {ω | ¬ ((succ ω)^[k] x).1 = N}) := by
    ext ω; simp [lastVisit]
  rw [this]
  refine (MeasurableSet.const _).inter ((measurableSet_mem_infAnc hsm x).inter ?_)
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  exact ((measurable_fst.comp (measurable_iterate hsm k x)) (measurableSet_singleton N)).compl

end AhlbergHoffman.R418.Back
