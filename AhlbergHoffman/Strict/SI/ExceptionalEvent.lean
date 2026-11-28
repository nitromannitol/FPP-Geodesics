/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Interfaces.SI

/-! # The original-input exceptional event, uniform over all crossing rules -/

public section

open MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.SI

theorem measurable_high_count (bHi : ℝ≥0) {x y : ℤ × ℤ} (path : grid.Walk x y) :
    Measurable (fun ω => siHighEdgeCount bHi ω path) := by
  classical
  unfold siHighEdgeCount
  induction path.darts with
  | nil => exact measurable_const
  | cons d ds ih =>
    have he : MeasurableSet {ω : Config | bHi < ω ⟨d.edge, d.edge_mem⟩} :=
      measurableSet_lt (f := fun _ : Config => bHi) measurable_const (measurable_pi_apply _)
    have hfun : (fun ω : Config =>
        ((d :: ds).filter fun d => bHi < ω ⟨d.edge, d.edge_mem⟩).length) =
        (fun ω => if bHi < ω ⟨d.edge, d.edge_mem⟩ then
          (ds.filter fun d => bHi < ω ⟨d.edge, d.edge_mem⟩).length + 1
        else (ds.filter fun d => bHi < ω ⟨d.edge, d.edge_mem⟩).length) := by
      funext ω
      by_cases hh : bHi < ω ⟨d.edge, d.edge_mem⟩ <;>
        simp only [List.filter_cons, hh, decide_true, decide_false, ite_true, ite_false,
          Bool.false_eq_true, List.length_cons]
    rw [hfun]
    exact Measurable.ite he (ih.add_const 1) ih

theorem measurableSet_fewHighEvent (bHi : ℝ≥0) (θ : ℝ)
    (S : Finset (ℤ × ℤ)) (m : ℕ) : MeasurableSet (siFewHighEvent bHi θ S m) := by
  let (x y : ℤ × ℤ) : Countable (grid.Walk x y) :=
    SimpleGraph.Walk.support_injective.countable
  unfold siFewHighEvent
  simp only [ofPred_exists, ofPred_and]
  refine MeasurableSet.iUnion fun x => (MeasurableSet.const _).inter (
    MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun path => ?_
    )
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_lt ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (measurable_high_count bHi path)) measurable_const))

theorem start_mem_region {S : Finset (ℤ × ℤ)} {x y : ℤ × ℤ} (path : grid.Walk x y)
    (hlen : 1 ≤ path.length)
    (hE : ∀ d ∈ path.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ siRegionEdges S) : x ∈ S := by
  cases path with
  | nil => simp only [SimpleGraph.Walk.length_nil] at hlen; omega
  | @cons x z y h tail =>
    have he := hE ⟨(x, z), h⟩ (by simp only [SimpleGraph.Walk.darts_cons, List.mem_cons,
      true_or])
    rw [siRegionEdges, Finset.mem_subtype] at he
    change s(x, z) ∈ S.sym2 at he
    exact (Finset.mk_mem_sym2_iff.mp he).1

theorem high_count_le_of_not_failure {bHi : ℝ≥0} {θ : ℝ} (hθ : 0 < θ)
    {S : Finset (ℤ × ℤ)} {m : ℕ} (hm : 1 ≤ m) {ω : Config}
    (hω : ω ∉ siFewHighEvent bHi θ S m) {x y : ℤ × ℤ} (path : grid.Walk x y)
    (hp : path.IsPath) (hlen : m ≤ path.length)
    (hE : ∀ d ∈ path.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ siRegionEdges S) :
    θ * m ≤ (siHighEdgeCount bHi ω path : ℝ) := by
  have hx := start_mem_region path (hm.trans hlen) hE
  have hcount : θ * path.length ≤ (siHighEdgeCount bHi ω path : ℝ) := by
    apply le_of_not_gt
    intro h
    exact hω ⟨x, hx, y, path, hp, hlen, h⟩
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlen) hθ.le).trans hcount

end AhlbergHoffman.Strict.SI
