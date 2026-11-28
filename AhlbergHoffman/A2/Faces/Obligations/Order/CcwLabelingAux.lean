/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Core.Ends
public import AhlbergHoffman.A2.PartA.LabelAuxOrder
public import AhlbergHoffman.A2.PartA.Obligations.Variation

/-!
# Relabeling three ends against an exterior end: helpers

Cutting the circle at an exterior end `E` turns the counterclockwise order of three further ends
into a strict linear order `a < b :↔ EndsCCW E a b`. Sorting three ends along it gives the labeling.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

/-- Every triple of distinct indices of `Fin 3` is the image of `(0, 1, 2)` under a permutation. -/
theorem ccwLabeling_exists_perm :
    ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by
  decide

/-- Sorting three elements along a strict total order given by pairwise comparability,
asymmetry and transitivity. -/
theorem ccwLabeling_exists_sorted (lt : Fin 3 → Fin 3 → Prop)
    (htot : ∀ i j, i ≠ j → lt i j ∨ lt j i) (hasymm : ∀ i j, lt i j → ¬ lt j i)
    (htrans : ∀ i j k, lt i j → lt j k → lt i k) :
    ∃ σ : Equiv.Perm (Fin 3), lt (σ 0) (σ 1) ∧ lt (σ 1) (σ 2) := by
  have key : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → lt i j → lt j k →
      ∃ σ : Equiv.Perm (Fin 3), lt (σ 0) (σ 1) ∧ lt (σ 1) (σ 2) := by
    intro i j k hij hik hjk h1 h2
    obtain ⟨σ, h0, h1', h2'⟩ := ccwLabeling_exists_perm i j k hij hik hjk
    exact ⟨σ, by rw [h0, h1']; exact h1, by rw [h1', h2']; exact h2⟩
  rcases htot 0 1 (by decide) with a | a <;> rcases htot 0 2 (by decide) with b | b <;>
    rcases htot 1 2 (by decide) with c | c
  · exact key 0 1 2 (by decide) (by decide) (by decide) a c
  · exact key 0 2 1 (by decide) (by decide) (by decide) b c
  · exact absurd c (hasymm _ _ (htrans _ _ _ b a))
  · exact key 2 0 1 (by decide) (by decide) (by decide) b a
  · exact key 1 0 2 (by decide) (by decide) (by decide) a b
  · exact absurd c (hasymm _ _ (htrans _ _ _ a b))
  · exact key 1 2 0 (by decide) (by decide) (by decide) c b
  · exact key 2 1 0 (by decide) (by decide) (by decide) c a

/-- Transitivity of the strict order cut at the end of `E`. -/
theorem ccwLabeling_trans_cut {E a b c : ℕ → ℤ × ℤ} (h₁ : EndsCCW E a b) (h₂ : EndsCCW E b c) :
    EndsCCW E a c :=
  PartA.endsCCW_trans h₁ h₂

/-- Two increasing steps of the cut order at `E` give a counterclockwise triple. -/
theorem ccwLabeling_endsCCW_of_cut {E a b c : ℕ → ℤ × ℤ} (h₁ : EndsCCW E a b)
    (h₂ : EndsCCW E b c) : EndsCCW a b c := by
  have h3 : EndsCCW b c E := h₂.rotate
  have h4 : EndsCCW b E a := h₁.rotate.rotate
  exact (PartA.endsCCW_trans h3 h4).rotate.rotate

end AhlbergHoffman.A2.Faces
