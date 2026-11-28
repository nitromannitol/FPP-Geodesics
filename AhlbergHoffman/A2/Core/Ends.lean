/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce

/-!
# Closed intervals of ends, and the basic API of the end order

Global ends are coalescence classes. The counterclockwise circular order of ends is `EndsCCW`
(the circular order lemma). Rooted linear orders are obtained by cutting at an exterior reference end. The closed
sectors `[L(x), U(x)]` are intervals of ends.

* `EndsIcc L U g`: the end of `g` lies in the closed counterclockwise interval of ends from `L` to `U`:
  `g` coalesces with `L` or with `U`, or its end is strictly counterclockwise between them.

Proved here, from the definitions only: `IsLastVisit.unique`, `ArgCCW.rotate`, `ArgCCW.not_swap`,
`EndsCCW.rotate`, `EndsCCW.not_swap`. That three distinct ends are always in one of the two orders, and
the transitivity properties of the circular order on rays, are the content of the circular order lemma.
-/

@[expose] public section

open Filter

namespace AhlbergHoffman.A2

/-- The end of `g` lies in the closed counterclockwise interval of ends from `L` to `U`: `g`
coalesces with `L` or `U`, or `L, g, U` are in strict counterclockwise order. -/
def EndsIcc (L U g : ℕ → ℤ × ℤ) : Prop :=
  Coalesce g L ∨ Coalesce g U ∨ EndsCCW L g U

theorem IsLastVisit.unique {g : ℕ → ℤ × ℤ} {n k k' : ℕ} (h : IsLastVisit g n k)
    (h' : IsLastVisit g n k') : k = k' := by
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd h'.1 (not_le.2 (h.2 k' hlt))
  · exact heq
  · exact absurd h.1 (not_le.2 (h'.2 k hgt))

theorem ArgCCW.rotate {z₁ z₂ z₃ : ℂ} (h : ArgCCW z₁ z₂ z₃) : ArgCCW z₂ z₃ z₁ := by
  obtain ⟨h1, h2, h3, h⟩ := h
  refine ⟨h2, h3, h1, ?_⟩
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem ArgCCW.not_swap {z₁ z₂ z₃ : ℂ} (h : ArgCCW z₁ z₂ z₃) : ¬ ArgCCW z₁ z₃ z₂ := by
  rintro ⟨-, -, -, h'⟩
  obtain ⟨-, -, -, h⟩ := h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h' with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;> linarith

theorem EndsCCW.rotate {g₁ g₂ g₃ : ℕ → ℤ × ℤ} (h : EndsCCW g₁ g₂ g₃) : EndsCCW g₂ g₃ g₁ := by
  filter_upwards [h] with n hn
  obtain ⟨k₁, k₂, k₃, h₁, h₂, h₃, hc⟩ := hn
  exact ⟨k₂, k₃, k₁, h₂, h₃, h₁, hc.rotate⟩

theorem EndsCCW.not_swap {g₁ g₂ g₃ : ℕ → ℤ × ℤ} (h : EndsCCW g₁ g₂ g₃) : ¬ EndsCCW g₁ g₃ g₂ := by
  intro h'
  obtain ⟨n, hn, hn'⟩ := (h.and h').exists
  obtain ⟨k₁, k₂, k₃, h₁, h₂, h₃, hc⟩ := hn
  obtain ⟨k₁', k₃', k₂', h₁', h₃', h₂', hc'⟩ := hn'
  obtain rfl := h₁.unique h₁'
  obtain rfl := h₂.unique h₂'
  obtain rfl := h₃.unique h₃'
  exact hc.not_swap hc'

end AhlbergHoffman.A2
