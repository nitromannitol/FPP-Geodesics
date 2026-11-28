/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.PeierlsAux
public import CurvatureVariance.Infra.Kesten.Walks
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Data.Int.Interval

/-!
# The Peierls count from a vertex

At most `4^j` walks of length `j` start at a vertex of `ℤ²`; with the single-path bound
(`PeierlsAux`) the probability that some simple path of length `j` from `x` has fewer than `j/2` usable
edges is at most `8^j q^{⌈j/2⌉}` (`measure_peierlsBad_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part1

theorem grid_adj_iff {v w : ℤ × ℤ} : grid.Adj v w ↔
    w = v + (1, 0) ∨ w = v + (0, 1) ∨ v = w + (1, 0) ∨ v = w + (0, 1) := by
  simp only [grid, SimpleGraph.fromRel_adj, ne_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  omega

/-- The four lattice neighbours of a vertex. -/
def gridNbhd (v : ℤ × ℤ) : Finset (ℤ × ℤ) := {v + (1, 0), v + (0, 1), v - (1, 0), v - (0, 1)}

theorem mem_gridNbhd {v w : ℤ × ℤ} : w ∈ gridNbhd v ↔ grid.Adj v w := by
  simp only [gridNbhd, Finset.mem_insert, Finset.mem_singleton, grid_adj_iff, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  omega

instance instLocallyFiniteGridPeierls : grid.LocallyFinite := fun v =>
  Fintype.ofFinset (gridNbhd v) fun _ => mem_gridNbhd

theorem grid_degree_le (v : ℤ × ℤ) : grid.degree v ≤ 4 := by
  have : grid.neighborFinset v = gridNbhd v := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, mem_gridNbhd]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, this]
  exact Finset.card_le_four

/-- The box of radius `k` about `u`. -/
def peierlsBox (u : ℤ × ℤ) (k : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (u.1 - k, u.2 - k) (u.1 + k, u.2 + k)

theorem mem_peierlsBox_of_walk {u w : ℤ × ℤ} (p : grid.Walk u w) : w ∈ peierlsBox u p.length := by
  induction p with
  | nil => simp [peierlsBox]
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    rw [grid_adj_iff] at h
    simp only [peierlsBox, Finset.mem_Icc, Prod.le_def] at ih ⊢
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h
    push_cast
    omega

/-- **The bad event at level `j`** (line 376): some simple path from `x` of length `j` has fewer than
`j/2` weight-usable edges. -/
def peierlsBad (b₀ : ℝ≥0) (x : ℤ × ℤ) (j : ℕ) : Set Config :=
  {ω | ∃ (y : ℤ × ℤ) (p : grid.Walk x y), p.IsPath ∧ p.length = j ∧ 2 * usableCount ω b₀ p < j}

theorem peierlsBad_eq (b₀ : ℝ≥0) (x : ℤ × ℤ) (j : ℕ) :
    peierlsBad b₀ x j = ⋃ y ∈ peierlsBox x j, ⋃ p ∈ grid.finsetWalkLength j x y,
      ⋃ (_ : p.IsPath), {ω : Config | 2 * usableCount ω b₀ p < j} := by
  ext ω
  simp only [peierlsBad, mem_ofPred_eq, mem_iUnion, SimpleGraph.mem_finsetWalkLength_iff,
    exists_prop]
  constructor
  · rintro ⟨y, p, hp, hl, h⟩
    refine ⟨y, ?_, p, hl, hp, h⟩
    rw [← hl]; exact mem_peierlsBox_of_walk p
  · rintro ⟨y, -, p, hl, hp, h⟩
    exact ⟨y, p, hp, hl, h⟩

theorem measurableSet_peierlsBad (b₀ : ℝ≥0) (x : ℤ × ℤ) (j : ℕ) :
    MeasurableSet (peierlsBad b₀ x j) := by
  rw [peierlsBad_eq]
  exact Finset.measurableSet_biUnion _ fun y _ => Finset.measurableSet_biUnion _ fun p _ =>
    MeasurableSet.iUnion fun _ => measurableSet_fewUsable b₀ j p

/-- **The Peierls count from a vertex**: the probability that some simple path from `x` of length `j`
has fewer than `j/2` usable edges is at most `8^j q^{⌈j/2⌉}`. -/
theorem measure_peierlsBad_le {P : Measure Config} {F : Measure ℝ≥0} (hP : IsIIDWeights P F)
    (b₀ : ℝ≥0) (x : ℤ × ℤ) (j : ℕ) :
    P (peierlsBad b₀ x j) ≤ 8 ^ j * F (Iio b₀) ^ ((j + 1) / 2) := by
  set c : ℝ≥0∞ := 2 ^ j * F (Iio b₀) ^ ((j + 1) / 2) with hc
  have hpath : ∀ {y : ℤ × ℤ} (p : grid.Walk x y), p ∈ grid.finsetWalkLength j x y →
      P (⋃ (_ : p.IsPath), {ω : Config | 2 * usableCount ω b₀ p < j}) ≤ c := by
    intro y p hp
    have hl := SimpleGraph.mem_finsetWalkLength_iff.1 hp
    by_cases h : p.IsPath
    · simp only [h, iUnion_true]
      have := measure_fewUsable_le hP b₀ p h
      rwa [hl] at this
    · simp [h]
  calc P (peierlsBad b₀ x j)
      ≤ ∑ y ∈ peierlsBox x j, ∑ p ∈ grid.finsetWalkLength j x y,
          P (⋃ (_ : p.IsPath), {ω : Config | 2 * usableCount ω b₀ p < j}) := by
        rw [peierlsBad_eq]
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        exact measure_biUnion_finset_le _ _
    _ ≤ ∑ y ∈ peierlsBox x j, ∑ _p ∈ grid.finsetWalkLength j x y, c :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun p hp => hpath p hp
    _ = (∑ y ∈ peierlsBox x j, ((grid.finsetWalkLength j x y).card : ℝ≥0∞)) * c := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 ^ j * c := by
        gcongr
        have := CurvatureVariance.Infra.Kesten.sum_card_finsetWalkLength_le grid_degree_le j x
          (peierlsBox x j)
        exact_mod_cast this
    _ = 8 ^ j * F (Iio b₀) ^ ((j + 1) / 2) := by
        rw [hc, ← mul_assoc, ← mul_pow]; norm_num

end AhlbergHoffman.Bigeo.Part1
