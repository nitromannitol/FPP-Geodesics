/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Wedge

/-!
# Prefix approximation forces infinitely many distinct rays
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.GapSetAux

/-- A set of rays which approaches a ray through every finite prefix, but omits that ray, is infinite. -/
theorem infinite_of_approaches_not_mem {L : ℕ → ℤ × ℤ} {S : Set (ℕ → ℤ × ℤ)}
    (hL : L ∉ S) (happroach : ∀ m, ∃ g ∈ S, AgreeUpTo g L m) : S.Infinite := by
  classical
  by_contra hInfinite
  have hfinite : S.Finite := Set.not_infinite.mp hInfinite
  have hseparates (g : ℕ → ℤ × ℤ) (hg : g ∈ S) : ∃ n, g n ≠ L n := by
    by_contra h
    have hEq : ∀ n, g n = L n := by
      intro n
      by_contra hne
      exact h ⟨n, hne⟩
    apply hL
    have heq : g = L := funext hEq
    rw [← heq]
    exact hg
  let d : (ℕ → ℤ × ℤ) → ℕ := fun g =>
    if hg : g ∈ S then Nat.find (hseparates g hg) else 0
  have hd (g : ℕ → ℤ × ℤ) (hg : g ∈ S) : g (d g) ≠ L (d g) := by
    dsimp [d]
    rw [dite_eq_left hg]
    exact Nat.find_spec (hseparates g hg)
  let N : ℕ := hfinite.toFinset.sup d
  have hbound (g : ℕ → ℤ × ℤ) (hg : g ∈ S) : d g ≤ N := by
    dsimp [N]
    exact Finset.le_sup (hfinite.mem_toFinset.mpr hg)
  obtain ⟨g, hg, hagree⟩ := happroach (N + 1)
  have hidx : d g ≤ N + 1 := (hbound g hg).trans (Nat.le_succ N)
  exact (hd g hg) (hagree (d g) (by omega))

end AhlbergHoffman.A2.PartB.GapSetAux
