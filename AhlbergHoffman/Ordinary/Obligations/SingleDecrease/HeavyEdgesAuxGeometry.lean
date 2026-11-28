/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.HeavyEdgesAux

/-! # Vertex sequences and heavy-edge counts. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.HeavyEdgesAux

open R413 Bigeo.Part1

def walkOfSeq (z : ℕ → ℤ × ℤ) : (m : ℕ) → (∀ k < m, grid.Adj (z k) (z (k + 1))) →
    grid.Walk (z 0) (z m)
  | 0, _ => SimpleGraph.Walk.nil
  | m + 1, h => (walkOfSeq z m fun k hk => h k (by omega)).concat (h m (by omega))

theorem length_walkOfSeq (z : ℕ → ℤ × ℤ) (m : ℕ) (h : ∀ k < m, grid.Adj (z k) (z (k + 1))) :
    (walkOfSeq z m h).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [walkOfSeq, ih]

theorem support_walkOfSeq (z : ℕ → ℤ × ℤ) (m : ℕ) (h : ∀ k < m, grid.Adj (z k) (z (k + 1))) :
    (walkOfSeq z m h).support = (List.range (m + 1)).map z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [walkOfSeq, SimpleGraph.Walk.support_concat, ih, List.range_succ (n := m + 1), List.map_append]
    simp

theorem isPath_walkOfSeq {z : ℕ → ℤ × ℤ} {m : ℕ} (h : ∀ k < m, grid.Adj (z k) (z (k + 1)))
    (hs : IsSimpleOn z m) : (walkOfSeq z m h).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, support_walkOfSeq]
  refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
  rw [List.mem_range] at hi hj
  exact hs i (by omega) j (by omega) hij


theorem heavyCount_walkOfSeq (ω : Config) (b : ℝ≥0) (z : ℕ → ℤ × ℤ) (m : ℕ)
    (h : ∀ k < m, grid.Adj (z k) (z (k + 1))) :
    heavyCount ω b (walkOfSeq z m h) =
      ((Finset.range m).filter (fun i => b < ω (toEdge (z i) (z (i + 1))))).card := by
  classical
  induction m with
  | zero => simp [walkOfSeq, heavyCount, walkEdgeList]
  | succ m ih =>
    have he : (⟨s(z m, z (m + 1)), h m (by omega)⟩ : Edge) =
        toEdge (z m) (z (m + 1)) := by
      apply Subtype.ext
      exact (coe_toEdge (h m (by omega))).symm
    have ih' := ih (fun k hk => h k (by omega))
    simp only [heavyCount, walkEdgeList, List.countP_map] at ih'
    simp only [walkOfSeq, heavyCount, walkEdgeList, SimpleGraph.Walk.darts_concat,
      List.countP_map, List.concat_eq_append, List.countP_append, List.countP_singleton,
      Function.comp_apply, decide_eq_true_eq]
    change List.countP _ (walkOfSeq z m _).darts +
      (if b < ω (⟨s(z m, z (m + 1)), h m (by omega)⟩ : Edge) then 1 else 0) = _
    rw [he]
    rw [ih']
    by_cases hm : b < ω (toEdge (z m) (z (m + 1))) <;>
      simp [Finset.range_add_one, Finset.filter_insert, hm,
        Finset.mem_filter, Finset.mem_range, Nat.add_comm]

end AhlbergHoffman.Ordinary.HeavyEdgesAux
