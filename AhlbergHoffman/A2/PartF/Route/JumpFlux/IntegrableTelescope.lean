/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Telescoping of disjoint monotone increments

An abstract form of the telescoping step for the flux comparison:
if `φ` is monotone on a set `P` of integers containing `0`, and `[u m, v m]`, `m ∈ s`,
are intervals with endpoints in `P`, ordered along `m` (`v m ≤ u m'` for `m < m'`) and bounded by `t ∈ P`,
then the sum of the increments `φ (v m) - φ (u m)` is at most `φ t - φ 0`.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartF

namespace JumpFluxAux

/-- Disjoint ordered increments of a function monotone on `P` sum to at most the total increment. -/
theorem sum_increments_le {φ : ℤ → ℝ} {P : Set ℤ}
    (hmono : ∀ u ∈ P, ∀ v ∈ P, u ≤ v → φ u ≤ φ v) (h0 : (0 : ℤ) ∈ P)
    (s : Finset ℕ) (u v : ℕ → ℤ) (hu : ∀ m ∈ s, u m ∈ P ∧ 0 ≤ u m) (hv : ∀ m ∈ s, v m ∈ P)
    (huv : ∀ m ∈ s, u m ≤ v m) (hord : ∀ m ∈ s, ∀ m' ∈ s, m < m' → v m ≤ u m') :
    ∀ t ∈ P, 0 ≤ t → (∀ m ∈ s, v m ≤ t) → ∑ m ∈ s, (φ (v m) - φ (u m)) ≤ φ t - φ 0 := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro t ht h0t _
    simp only [Finset.sum_empty, sub_nonneg]
    exact hmono 0 h0 t ht h0t
  | insert a s hlt ih =>
    intro t ht h0t hle
    have haS : a ∉ s := fun h => lt_irrefl _ (hlt a h)
    have hmem : ∀ m ∈ s, m ∈ insert a s := fun m hm => Finset.mem_insert_of_mem hm
    have ih' := ih (fun m hm => hu m (hmem m hm)) (fun m hm => hv m (hmem m hm))
      (fun m hm => huv m (hmem m hm))
      (fun m hm m' hm' hmm' => hord m (hmem m hm) m' (hmem m' hm') hmm')
      (u a) (hu a (Finset.mem_insert_self a s)).1 (hu a (Finset.mem_insert_self a s)).2
      (fun m hm => hord m (hmem m hm) a (Finset.mem_insert_self a s) (hlt m hm))
    rw [Finset.sum_insert haS]
    have hva := hle a (Finset.mem_insert_self a s)
    have h2 := hmono (v a) (hv a (Finset.mem_insert_self a s)) t ht hva
    linarith

end JumpFluxAux

end AhlbergHoffman.A2.PartF
