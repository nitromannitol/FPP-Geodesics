/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Usable
public import AhlbergHoffman.Statements.IsIIDWeights
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Sum

/-!
# The Peierls bound for a single path

For a simple path `p` of length `j` in `ℤ²` and i.i.d. weights with `q = ν([0, b₀))`, the probability that
`p` has fewer than `j/2` weight-usable edges is at most `2^j q^{⌈j/2⌉}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part1

/-- The edges of a walk, as a list of elements of the edge type. -/
def walkEdgeList {u v : ℤ × ℤ} (p : grid.Walk u v) : List Edge :=
  p.darts.map fun d => ⟨d.edge, d.edge_mem⟩

theorem length_walkEdgeList {u v : ℤ × ℤ} (p : grid.Walk u v) : (walkEdgeList p).length = p.length := by
  simp [walkEdgeList]

theorem nodup_walkEdgeList {u v : ℤ × ℤ} {p : grid.Walk u v} (hp : p.IsPath) :
    (walkEdgeList p).Nodup := by
  have h : (walkEdgeList p).map Subtype.val = p.edges := by
    simp [walkEdgeList, List.map_map, SimpleGraph.Walk.edges]
  have h2 : ((walkEdgeList p).map Subtype.val).Nodup := by rw [h]; exact hp.isTrail.edges_nodup
  exact h2.of_map _

theorem usableCount_eq_countP (ω : Config) (b₀ : ℝ≥0) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    usableCount ω b₀ p = (walkEdgeList p).countP (fun e => decide (b₀ ≤ ω e)) := by
  unfold usableCount walkEdgeList
  rw [List.countP_map]; rfl

theorem measurable_countP_edges (b₀ : ℝ≥0) (L : List Edge) :
    Measurable fun ω : Config => L.countP (fun e => decide (b₀ ≤ ω e)) := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    exact ih.add (Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply a))
      measurable_const measurable_const)

theorem measurableSet_fewUsable (b₀ : ℝ≥0) (j : ℕ) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    MeasurableSet {ω : Config | 2 * usableCount ω b₀ p < j} := by
  have h : Measurable fun ω : Config => 2 * usableCount ω b₀ p := by
    simp only [usableCount_eq_countP]
    exact (measurable_countP_edges b₀ _).const_mul 2
  exact measurableSet_lt h measurable_const

theorem exists_low_subset (ω : Config) (b₀ : ℝ≥0) (T : Finset Edge) (j : ℕ) (hT : T.card = j)
    (h : 2 * (T.filter fun e => b₀ ≤ ω e).card < j) :
    ∃ S ∈ T.powersetCard ((j + 1) / 2), ∀ e ∈ S, ω e < b₀ := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun e => b₀ ≤ ω e)
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (s := T.filter fun e => ¬ b₀ ≤ ω e)
    (n := (j + 1) / 2) (by omega)
  refine ⟨S, Finset.mem_powersetCard.2 ⟨hS.trans (Finset.filter_subset _ _), hc⟩, fun e he => ?_⟩
  exact not_le.1 (Finset.mem_filter.1 (hS he)).2

theorem measure_forall_lt {P : Measure Config} {F : Measure ℝ≥0} (hP : IsIIDWeights P F) (b₀ : ℝ≥0)
    (S : Finset Edge) : P {ω : Config | ∀ e ∈ S, ω e < b₀} = F (Iio b₀) ^ S.card := by
  have h : {ω : Config | ∀ e ∈ S, ω e < b₀} = ⋂ e ∈ S, (fun ω : Config => ω e) ⁻¹' Iio b₀ := by
    ext ω; simp
  rw [h, hP.1.measure_inter_preimage_eq_mul S (fun e _ => measurableSet_Iio)]
  rw [Finset.prod_congr rfl (fun e _ => ?_), Finset.prod_const]
  rw [← Measure.map_apply_of_aemeasurable (hP.2 e).aemeasurable measurableSet_Iio, (hP.2 e).map_eq]

/-- **One path** (line 380): a simple path of length `j` has fewer than `j/2` usable edges with
probability at most `2^j q^{⌈j/2⌉}`. -/
theorem measure_fewUsable_le {P : Measure Config} {F : Measure ℝ≥0} (hP : IsIIDWeights P F)
    (b₀ : ℝ≥0) {u v : ℤ × ℤ} (p : grid.Walk u v) (hp : p.IsPath) :
    P {ω : Config | 2 * usableCount ω b₀ p < p.length} ≤
      2 ^ p.length * F (Iio b₀) ^ ((p.length + 1) / 2) := by
  set T : Finset Edge := (walkEdgeList p).toFinset with hTdef
  have hcard : T.card = p.length := by
    rw [hTdef, List.toFinset_card_of_nodup (nodup_walkEdgeList hp), length_walkEdgeList]
  have hsub : {ω : Config | 2 * usableCount ω b₀ p < p.length} ⊆
      ⋃ S ∈ T.powersetCard ((p.length + 1) / 2), {ω : Config | ∀ e ∈ S, ω e < b₀} := by
    intro ω hω
    have hc : usableCount ω b₀ p = (T.filter fun e => b₀ ≤ ω e).card := by
      rw [usableCount_eq_countP, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((nodup_walkEdgeList hp).filter _)]
      congr 1
      ext e
      simp [hTdef]
    have := exists_low_subset ω b₀ T p.length hcard (by rw [← hc]; exact hω)
    obtain ⟨S, hS, hlow⟩ := this
    exact mem_biUnion hS hlow
  calc P {ω : Config | 2 * usableCount ω b₀ p < p.length}
      ≤ P (⋃ S ∈ T.powersetCard ((p.length + 1) / 2), {ω : Config | ∀ e ∈ S, ω e < b₀}) :=
        measure_mono hsub
    _ ≤ ∑ S ∈ T.powersetCard ((p.length + 1) / 2), P {ω : Config | ∀ e ∈ S, ω e < b₀} :=
        measure_biUnion_finset_le _ _
    _ = ∑ S ∈ T.powersetCard ((p.length + 1) / 2), F (Iio b₀) ^ ((p.length + 1) / 2) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [measure_forall_lt hP, (Finset.mem_powersetCard.1 hS).2]
    _ = ((p.length.choose ((p.length + 1) / 2) : ℕ) : ℝ≥0∞) * F (Iio b₀) ^ ((p.length + 1) / 2) := by
        rw [Finset.sum_const, Finset.card_powersetCard, hcard, nsmul_eq_mul]
    _ ≤ 2 ^ p.length * F (Iio b₀) ^ ((p.length + 1) / 2) := by
        gcongr
        exact_mod_cast Nat.choose_le_two_pow _ _

end AhlbergHoffman.Bigeo.Part1
