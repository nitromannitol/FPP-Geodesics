/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Edge
public import AhlbergHoffman.R413.Chunk.Path
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The strips `|r - l h| ≤ R s` have disjoint internal edge sets

Auxiliary lemmas for `measure_iInter_compl_strip_le_pow`. For a real `c` and a width `ρ` the set
`stripEdges b c ρ` consists of the grid edges with both endpoints in the strip `|r - c| ≤ ρ`, where
`r = rc b` is the transverse coordinate. Two such strips of the same width whose centers are
more than `2 ρ` apart have disjoint edge sets, and the centers `l ⌈(2 R + 4) s⌉` of the translated
strips are separated by more than `2 R s`.
-/

@[expose] public section

namespace AhlbergHoffman.Ordinary.StripTranslatesAux

/-- The edges with both endpoints in the strip `|r - c| ≤ ρ`. -/
def stripEdges (b c ρ : ℝ) : Set Edge :=
  {e | ∀ u ∈ (e.1 : Sym2 (ℤ × ℤ)), |R413.rc b u - c| ≤ ρ}

lemma disjoint_stripEdges {b c c' ρ : ℝ} (h : 2 * ρ < |c - c'|) :
    Disjoint (stripEdges b c ρ) (stripEdges b c' ρ) := by
  rw [Set.disjoint_left]
  intro e he he'
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | _ x y =>
    have h1 := abs_le.1 (he x (Sym2.mem_mk_left x y))
    have h2 := abs_le.1 (he' x (Sym2.mem_mk_left x y))
    have h3 : |c - c'| ≤ 2 * ρ := abs_le.2 ⟨by linarith [h1.1, h1.2, h2.1, h2.2],
      by linarith [h1.1, h1.2, h2.1, h2.2]⟩
    exact absurd h (not_lt.2 h3)

/-- The centers of the translated strips are more than `2 R s` apart. -/
lemma two_mul_lt_abs_sub {R : ℝ} {s : ℕ} (hs : 1 ≤ s) {l l' : ℕ} (hll : l ≠ l') :
    2 * (R * s) < |((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) - ((l' * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ)| := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hh : (2 * R + 4) * (s : ℝ) ≤ (⌈(2 * R + 4) * (s : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hl : (1 : ℝ) ≤ |(l : ℝ) - l'| := by
    rcases lt_or_gt_of_ne hll with h | h
    · have : (l : ℝ) + 1 ≤ l' := by exact_mod_cast h
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have : (l' : ℝ) + 1 ≤ l := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
  have heq : ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) - ((l' * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) =
      ((l : ℝ) - l') * (⌈(2 * R + 4) * (s : ℝ)⌉₊ : ℝ) := by
    push_cast
    ring
  have hpos : (0 : ℝ) ≤ (⌈(2 * R + 4) * (s : ℝ)⌉₊ : ℝ) := Nat.cast_nonneg _
  rw [heq, abs_mul, abs_of_nonneg hpos]
  nlinarith

end AhlbergHoffman.Ordinary.StripTranslatesAux
