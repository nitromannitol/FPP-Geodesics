/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsRay
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.R418.Rayb.Supporting

/-!
# Helper for exact avoidance: a bigeodesic cannot have infinitely many ancestors

If every earlier vertex `γ (-i)` of a bigeodesic `γ` on a metric configuration has its forward suffix
equal to one of two paths `G₁ (γ (-i))`, `G₂ (γ (-i))` whose ancestor sets at `γ 0` are finite, we get a
contradiction (Part III, Section 4.4: "infinitely many earlier vertices lie in the union of
the one or two finite sets of ancestors of `w`").
-/

public section

open Set

namespace AhlbergHoffman.A2.Prescribed

/-- The earlier vertices `γ (-i)` of a bigeodesic on a metric configuration are pairwise distinct. -/
theorem avoidanceAux_injective_neg {ω : Config} (hω : IsMetricConfig ω) {γ : ℤ → ℤ × ℤ}
    (hγ : IsBigeodesic ω γ) : Function.Injective fun i : ℕ => γ (-(i : ℤ)) := by
  have key : ∀ i j : ℕ, i < j → γ (-(i : ℤ)) ≠ γ (-(j : ℤ)) := by
    intro i j hij h
    have hr : IsRay ω (fun k : ℕ => γ (-(j : ℤ) + k)) := hγ (-(j : ℤ))
    have hi := R418.isRay_injective_of_pos hω.1 hr (a₁ := 0) (a₂ := j - i)
      (by
        show γ (-(j : ℤ) + ((0 : ℕ) : ℤ)) = γ (-(j : ℤ) + ((j - i : ℕ) : ℤ))
        have : -(j : ℤ) + ((j - i : ℕ) : ℤ) = -(i : ℤ) := by omega
        rw [this]
        simpa using h.symm)
    omega
  intro i j hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key i j h hij
  · exact key j i h hij.symm

/-- **No bigeodesic with two finite ancestor sets.** On a metric configuration, a bigeodesic `γ` whose
forward suffix from `γ (-i)` is `G₁ (γ (-i))` or `G₂ (γ (-i))` for every `i`, where the ancestor sets of
`γ 0` for `G₁`, `G₂` are finite, does not exist. -/
theorem avoidanceAux_false_of_suffix {ω : Config} (hω : IsMetricConfig ω) {γ : ℤ → ℤ × ℤ}
    (hγ : IsBigeodesic ω γ) {G₁ G₂ : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : ∀ i : ℕ, (fun k : ℕ => γ ((k : ℤ) - i)) = G₁ (γ (-(i : ℤ))) ∨
      (fun k : ℕ => γ ((k : ℤ) - i)) = G₂ (γ (-(i : ℤ))))
    (hfin₁ : (ancestors G₁ (γ 0)).Finite) (hfin₂ : (ancestors G₂ (γ 0)).Finite) : False := by
  have hsub : range (fun i : ℕ => γ (-(i : ℤ))) ⊆ ancestors G₁ (γ 0) ∪ ancestors G₂ (γ 0) := by
    rintro _ ⟨i, rfl⟩
    have h0 : γ (((i : ℕ) : ℤ) - i) = γ 0 := by simp
    rcases hG i with h | h
    · left
      exact ⟨i, by rw [← h]; exact h0⟩
    · right
      exact ⟨i, by rw [← h]; exact h0⟩
  have hfin : (range (fun i : ℕ => γ (-(i : ℤ)))).Finite := (hfin₁.union hfin₂).subset hsub
  exact Set.infinite_range_of_injective (avoidanceAux_injective_neg hω hγ) hfin

end AhlbergHoffman.A2.Prescribed
