/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Staircase

/-!
# Walk costs and the exchange of two meeting walks

Auxiliary lemmas for the exchange inequality (7.1) (`passageTimeIn_stair_exchange`): the cost of a walk is additive
over concatenation and invariant under reversal, the internal passage time is symmetric, and if every pair of walks
`x → z` and `y → w` inside a set `V` shares a vertex, then
`D_V(x, w) + D_V(y, z) ≤ D_V(x, z) + D_V(y, w)`.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary

open SimpleGraph

/-- The nearest-neighbour graph `grid` is the planar square lattice. -/
theorem grid_eq_squareLattice_aux : grid = Planar.squareLattice :=
  Planar.squareLattice_eq_fromRel.symm

/-- The cost of a concatenation is the sum of the costs. -/
theorem walkCost_append_aux (ω : Config) {u v w : ℤ × ℤ} (p : grid.Walk u v) (q : grid.Walk v w) :
    walkCost ω (p.append q) = walkCost ω p + walkCost ω q := by
  simp [walkCost, Walk.darts_append]

/-- Reversing a walk does not change its cost. -/
theorem walkCost_reverse_aux (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.reverse = walkCost ω p := by
  simp only [walkCost, Walk.darts_reverse, List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  simp only [Function.comp_apply]
  congr 1
  exact Subtype.ext (Dart.edge_symm d)

/-- The internal passage time is symmetric. -/
theorem passageTimeIn_comm (ω : Config) (V : Set (ℤ × ℤ)) (x y : ℤ × ℤ) :
    passageTimeIn ω V x y = passageTimeIn ω V y x := by
  have key : ∀ x y : ℤ × ℤ, passageTimeIn ω V x y ≤ passageTimeIn ω V y x := by
    intro x y
    refine le_iInf₂ fun p hp => ?_
    have h := passageTimeIn_le_walkCost ω p.reverse (V := V) fun v hv => hp v (by simpa using hv)
    rwa [walkCost_reverse_aux] at h
  exact le_antisymm (key x y) (key y x)

/-- A bound by `c i + c' j` for all `i, j` is a bound by the sum of the infima. -/
theorem le_add_iInf_of_forall {ι κ : Sort*} (A : ℝ≥0∞) (f : ι → ℝ≥0∞) (g : κ → ℝ≥0∞)
    (h : ∀ i j, A ≤ f i + g j) : A ≤ iInf f + iInf g := by
  rw [ENNReal.iInf_add]
  refine le_iInf fun i => ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun j => h i j

/-- If every pair of walks `x → z` and `y → w` inside `V` shares a vertex, then the internal passage times in `V`
satisfy the exchange inequality `D(x, w) + D(y, z) ≤ D(x, z) + D(y, w)`. -/
theorem passageTimeIn_exchange_of_meet (ω : Config) (V : Set (ℤ × ℤ)) {x y z w : ℤ × ℤ}
    (h : ∀ (P : grid.Walk x z) (Q : grid.Walk y w), (∀ v ∈ P.support, v ∈ V) → (∀ v ∈ Q.support, v ∈ V) →
      ∃ v, v ∈ P.support ∧ v ∈ Q.support) :
    passageTimeIn ω V x w + passageTimeIn ω V y z ≤ passageTimeIn ω V x z + passageTimeIn ω V y w := by
  have key : ∀ (P : grid.Walk x z) (Q : grid.Walk y w), (∀ v ∈ P.support, v ∈ V) → (∀ v ∈ Q.support, v ∈ V) →
      passageTimeIn ω V x w + passageTimeIn ω V y z ≤ (walkCost ω P : ℝ≥0∞) + (walkCost ω Q : ℝ≥0∞) := by
    intro P Q hP hQ
    obtain ⟨v, hvP, hvQ⟩ := h P Q hP hQ
    have hP1 : ∀ u ∈ (P.takeUntil v hvP).support, u ∈ V := fun u hu => hP u (P.support_takeUntil_subset_support hvP hu)
    have hP2 : ∀ u ∈ (P.dropUntil v hvP).support, u ∈ V := fun u hu => hP u (P.support_dropUntil_subset_support hvP hu)
    have hQ1 : ∀ u ∈ (Q.takeUntil v hvQ).support, u ∈ V := fun u hu => hQ u (Q.support_takeUntil_subset_support hvQ hu)
    have hQ2 : ∀ u ∈ (Q.dropUntil v hvQ).support, u ∈ V := fun u hu => hQ u (Q.support_dropUntil_subset_support hvQ hu)
    have h1 : passageTimeIn ω V x w ≤
        (walkCost ω (P.takeUntil v hvP) : ℝ≥0∞) + (walkCost ω (Q.dropUntil v hvQ) : ℝ≥0∞) := by
      have := passageTimeIn_le_walkCost ω ((P.takeUntil v hvP).append (Q.dropUntil v hvQ)) (V := V) fun u hu => by
        rcases (Walk.mem_support_append_iff _ _).1 hu with hu | hu
        · exact hP1 u hu
        · exact hQ2 u hu
      rwa [walkCost_append_aux, ENNReal.coe_add] at this
    have h2 : passageTimeIn ω V y z ≤
        (walkCost ω (Q.takeUntil v hvQ) : ℝ≥0∞) + (walkCost ω (P.dropUntil v hvP) : ℝ≥0∞) := by
      have := passageTimeIn_le_walkCost ω ((Q.takeUntil v hvQ).append (P.dropUntil v hvP)) (V := V) fun u hu => by
        rcases (Walk.mem_support_append_iff _ _).1 hu with hu | hu
        · exact hQ1 u hu
        · exact hP2 u hu
      rwa [walkCost_append_aux, ENNReal.coe_add] at this
    have hPc : (walkCost ω P : ℝ≥0∞) =
        (walkCost ω (P.takeUntil v hvP) : ℝ≥0∞) + (walkCost ω (P.dropUntil v hvP) : ℝ≥0∞) := by
      conv_lhs => rw [← P.take_spec hvP]
      rw [walkCost_append_aux, ENNReal.coe_add]
    have hQc : (walkCost ω Q : ℝ≥0∞) =
        (walkCost ω (Q.takeUntil v hvQ) : ℝ≥0∞) + (walkCost ω (Q.dropUntil v hvQ) : ℝ≥0∞) := by
      conv_lhs => rw [← Q.take_spec hvQ]
      rw [walkCost_append_aux, ENNReal.coe_add]
    calc passageTimeIn ω V x w + passageTimeIn ω V y z
        ≤ ((walkCost ω (P.takeUntil v hvP) : ℝ≥0∞) + (walkCost ω (Q.dropUntil v hvQ) : ℝ≥0∞)) +
          ((walkCost ω (Q.takeUntil v hvQ) : ℝ≥0∞) + (walkCost ω (P.dropUntil v hvP) : ℝ≥0∞)) :=
          add_le_add h1 h2
      _ = (walkCost ω P : ℝ≥0∞) + (walkCost ω Q : ℝ≥0∞) := by rw [hPc, hQc]; ring
  unfold passageTimeIn
  refine le_add_iInf_of_forall _ _ _ fun P Q => ?_
  refine le_add_iInf_of_forall _ _ _ fun hP hQ => ?_
  exact key P Q hP hQ

end AhlbergHoffman.Ordinary
