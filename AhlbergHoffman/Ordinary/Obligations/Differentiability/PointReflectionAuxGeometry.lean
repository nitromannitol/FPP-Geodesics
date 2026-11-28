/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.R413.Chunk.Path
public import AhlbergHoffman.Infra.Ergodic.IIDPermutationEquiv

/-!
# Point reflection and path reversal

The point reflection `z ↦ -z` is an automorphism of the grid. It permutes the edges, so it preserves every i.i.d.
law. Reflecting a path and reversing its parameter preserves its cost (in the reflected configuration), its
oriented displacement under a linear functional, and the symmetric strip `{|x| ≤ X, |r| ≤ Y}`, and exchanges
the roles of the start and the end up to sign.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Ordinary.PointReflectionAux

open AhlbergHoffman

/-- The point reflection `z ↦ -z` as an automorphism of the grid. -/
def negIso : grid ≃g grid where
  toEquiv := ⟨fun z => -z, fun z => -z, neg_neg, neg_neg⟩
  map_rel_iff' := by
    intro a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [grid, SimpleGraph.fromRel_adj, Equiv.coe_fn_mk, ne_eq, Prod.neg_mk, Prod.mk.injEq,
      Prod.mk_add_mk]
    omega

@[simp] theorem negIso_apply (z : ℤ × ℤ) : negIso z = -z := rfl

theorem adj_neg {x y : ℤ × ℤ} (h : grid.Adj x y) : grid.Adj (-x) (-y) :=
  negIso.map_adj_iff.2 h

/-- The edge permutation induced by the point reflection. -/
def edgeNeg : Equiv.Perm Edge := negIso.mapEdgeSet

theorem edgeNeg_toEdge {x y : ℤ × ℤ} (h : grid.Adj x y) :
    edgeNeg (R413.toEdge x y) = R413.toEdge (-x) (-y) := by
  apply Subtype.ext
  rw [R413.coe_toEdge (adj_neg h)]
  change Sym2.map (fun z : ℤ × ℤ => -z) (R413.toEdge x y : Sym2 (ℤ × ℤ)) = _
  rw [R413.coe_toEdge h]
  simp [Sym2.map_mk]

theorem edgeNeg_edgeNeg (e : Edge) : edgeNeg (edgeNeg e) = e := by
  apply Subtype.ext
  change Sym2.map (fun z : ℤ × ℤ => -z) (Sym2.map (fun z : ℤ × ℤ => -z) (e : Sym2 (ℤ × ℤ))) = _
  rw [Sym2.map_map]
  simp

theorem comp_edgeNeg_comp_edgeNeg (ω : Config) : (ω ∘ edgeNeg) ∘ edgeNeg = ω := by
  funext e
  simp [edgeNeg_edgeNeg]

theorem toEdge_comm {x y : ℤ × ℤ} (h : grid.Adj x y) : R413.toEdge y x = R413.toEdge x y := by
  apply Subtype.ext
  rw [R413.coe_toEdge h, R413.coe_toEdge h.symm, Sym2.eq_swap]

/-- The reflected and reversed path: `k ↦ -z (l - k)`. -/
def rev (z : ℕ → ℤ × ℤ) (l : ℕ) : ℕ → ℤ × ℤ := fun k => -z (l - k)

@[simp] theorem rev_zero (z : ℕ → ℤ × ℤ) (l : ℕ) : rev z l 0 = -z l := by simp [rev]

@[simp] theorem rev_last (z : ℕ → ℤ × ℤ) (l : ℕ) : rev z l l = -z 0 := by simp [rev]

theorem isLPath_rev {z : ℕ → ℤ × ℤ} {l : ℕ} (hz : R413.IsLPath z l) : R413.IsLPath (rev z l) l := by
  intro k hk
  have h := hz (l - k - 1) (by omega)
  have e1 : l - k - 1 + 1 = l - k := by omega
  have e2 : l - (k + 1) = l - k - 1 := by omega
  rw [e1] at h
  simp only [rev, e2]
  exact adj_neg h.symm

theorem abs_fst_rev (z : ℕ → ℤ × ℤ) (l k : ℕ) :
    |(((rev z l k).1 : ℤ) : ℝ)| = |(((z (l - k)).1 : ℤ) : ℝ)| := by
  simp [rev]

theorem abs_rc_rev (b : ℝ) (z : ℕ → ℤ × ℤ) (l k : ℕ) :
    |R413.rc b (rev z l k)| = |R413.rc b (z (l - k))| := by
  simp only [rev, R413.rc, Prod.snd_neg, Prod.fst_neg, Int.cast_neg]
  rw [← abs_neg]
  congr 1
  ring

theorem linZ_neg (m₀ a b : ℝ) (y : ℤ × ℤ) : R413.linZ m₀ a b (-y) = -R413.linZ m₀ a b y := by
  simp only [R413.linZ, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  ring

/-- The reflected reversed path has the same cost in the reflected configuration. -/
theorem segCost_rev (ω : Config) {z : ℕ → ℤ × ℤ} {l : ℕ} (hz : R413.IsLPath z l) :
    R413.segCost (ω ∘ edgeNeg) (rev z l) 0 l = R413.segCost ω z 0 l := by
  unfold R413.segCost
  rw [← Finset.range_eq_Ico]
  rw [← Finset.sum_range_reflect (fun j => (ω (R413.toEdge (z j) (z (j + 1))) : ℝ)) l]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < l := Finset.mem_range.1 hk
  have h := hz (l - 1 - k) (by omega)
  have e1 : l - 1 - k + 1 = l - k := by omega
  have e2 : l - (k + 1) = l - 1 - k := by omega
  rw [e1] at h
  have hadj : grid.Adj (-z (l - k)) (-z (l - 1 - k)) := adj_neg h.symm
  simp only [Function.comp_apply, rev, e1, e2]
  rw [edgeNeg_toEdge hadj, neg_neg, neg_neg, toEdge_comm h]

/-- Reflection and reversal turn a path from `S` to `T` of small defect into a path of the same defect in the
reflected configuration whose reflected endpoints lie in `T` and `S`. -/
theorem exists_reflect (ω : Config) (m₀ a b X Y d : ℝ) (S T : Set (ℤ × ℤ))
    (h : ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 ∈ S ∧ z l ∈ T ∧
        (∀ k ≤ l, |((z k).1 : ℝ)| ≤ X ∧ |R413.rc b (z k)| ≤ Y) ∧
        R413.segCost ω z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - d) :
    ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ -(z 0) ∈ T ∧ -(z l) ∈ S ∧
        (∀ k ≤ l, |((z k).1 : ℝ)| ≤ X ∧ |R413.rc b (z k)| ≤ Y) ∧
        R413.segCost (ω ∘ edgeNeg) z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - d := by
  obtain ⟨z, l, hz, hS, hT, hstrip, hcost⟩ := h
  refine ⟨rev z l, l, isLPath_rev hz, ?_, ?_, ?_, ?_⟩
  · simpa using hT
  · simpa using hS
  · intro k hk
    rw [abs_fst_rev, abs_rc_rev]
    exact hstrip (l - k) (by omega)
  · rw [segCost_rev ω hz, rev_zero, rev_last, linZ_neg, linZ_neg]
    linarith

/-- The converse of `exists_reflect`: a path from `-T` to `-S` of small defect gives, after reflection and reversal,
a path from `S` to `T` of the same defect in the reflected configuration. -/
theorem exists_of_reflect (ω : Config) (m₀ a b X Y d : ℝ) (S T : Set (ℤ × ℤ))
    (h : ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ -(z 0) ∈ T ∧ -(z l) ∈ S ∧
        (∀ k ≤ l, |((z k).1 : ℝ)| ≤ X ∧ |R413.rc b (z k)| ≤ Y) ∧
        R413.segCost ω z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - d) :
    ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 ∈ S ∧ z l ∈ T ∧
        (∀ k ≤ l, |((z k).1 : ℝ)| ≤ X ∧ |R413.rc b (z k)| ≤ Y) ∧
        R413.segCost (ω ∘ edgeNeg) z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - d := by
  obtain ⟨z, l, hz, hT, hS, hstrip, hcost⟩ := h
  refine ⟨rev z l, l, isLPath_rev hz, ?_, ?_, ?_, ?_⟩
  · simpa using hS
  · simpa using hT
  · intro k hk
    rw [abs_fst_rev, abs_rc_rev]
    exact hstrip (l - k) (by omega)
  · rw [segCost_rev ω hz, rev_zero, rev_last, linZ_neg, linZ_neg]
    linarith

/-- The two path events of the statement correspond under the point reflection of the configuration. -/
theorem exists_neg_iff (ω : Config) (m₀ a b X Y d : ℝ) (S T : Set (ℤ × ℤ)) :
    (∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ -(z 0) ∈ T ∧ -(z l) ∈ S ∧
        (∀ k ≤ l, |((z k).1 : ℝ)| ≤ X ∧ |R413.rc b (z k)| ≤ Y) ∧
        R413.segCost ω z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - d) ↔
    ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 ∈ S ∧ z l ∈ T ∧
        (∀ k ≤ l, |((z k).1 : ℝ)| ≤ X ∧ |R413.rc b (z k)| ≤ Y) ∧
        R413.segCost (ω ∘ edgeNeg) z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - d := by
  refine ⟨exists_of_reflect ω m₀ a b X Y d S T, fun h => ?_⟩
  have := exists_reflect (ω ∘ edgeNeg) m₀ a b X Y d S T h
  rwa [comp_edgeNeg_comp_edgeNeg] at this

end AhlbergHoffman.Ordinary.PointReflectionAux
