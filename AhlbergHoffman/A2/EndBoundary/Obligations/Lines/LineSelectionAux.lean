/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockNested
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockLimit
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.LineShift

/-!
# Auxiliary lemmas for `exists_lineSelection`

Pointwise steps of the assembly of `lem:oneblock` and the selected lines
(Part IV, Section 2.1): a bigeodesic through an occupied site
re-indexed to pass through the root at index `0`, the limit line of the nested lines at one
configuration, and the transport of the conclusion along the lattice shift.
-/

public section

namespace AhlbergHoffman.A2.EndBoundary

/-- Consecutive vertices of a bigeodesic are adjacent. -/
theorem lineSelectionAux_adj_of_isBigeodesic {ω : Config} {g : ℤ → ℤ × ℤ}
    (h : IsBigeodesic ω g) (j : ℤ) : grid.Adj (g j) (g (j + 1)) := by
  obtain ⟨hg, -⟩ := h j
  simpa using hg 0

/-- An occupied site is the index-`0` vertex of an injective bigeodesic line (re-indexing). -/
theorem lineSelectionAux_rootLine {ω : Config} {o : ℤ × ℤ} (h : IsOccupied ω o) :
    ∃ g : ℤ → ℤ × ℤ, ∃ _ : ∀ j : ℤ, grid.Adj (g j) (g (j + 1)),
      g 0 = o ∧ Function.Injective g ∧ IsBigeodesic ω g := by
  obtain ⟨g, hinj, hbi, j₀, hj₀⟩ := h
  refine ⟨fun k => g (j₀ + k), fun j => ?_, by simpa using hj₀, ?_, ?_⟩
  · show grid.Adj (g (j₀ + j)) (g (j₀ + (j + 1)))
    rw [← add_assoc]
    exact lineSelectionAux_adj_of_isBigeodesic hbi _
  · intro a b hab
    exact add_left_cancel (hinj hab)
  · intro i
    have e : (fun k : ℕ => g (j₀ + (i + (k : ℤ)))) = fun k : ℕ => g (j₀ + i + (k : ℤ)) := by
      funext k
      rw [add_assoc]
    show IsRay ω (fun k : ℕ => g (j₀ + (i + (k : ℤ))))
    rw [e]
    exact hbi _

/-- The limit line `j ↦ Q |j| j` of nested lines at one configuration (`exists_line_of_nestedLines`). -/
theorem lineSelectionAux_limit (ω : Config) (Q : ℕ → Config → ℤ → ℤ × ℤ) (m : ℕ → Config → ℕ)
    (hn : ∀ s : ℕ, s / 2 + 1 ≤ m s ω ∧
          (∃ _ : (∀ j : ℤ, grid.Adj (Q s ω j) (Q s ω (j + 1))),
            Q s ω 0 = (0 : ℤ × ℤ) ∧ Function.Injective (Q s ω) ∧ IsBigeodesic ω (Q s ω)) ∧
          (∀ j : ℤ, |j| ≤ (s : ℤ) + 1 → Q (s + 1) ω j = Q s ω j) ∧
          ∀ s' : ℕ, s ≤ s' → ∃ hq : (∀ j : ℤ, grid.Adj (Q s' ω j) (Q s' ω (j + 1))),
            BlockTest ω (Q s' ω) hq
              (if s % 2 = 0 then ((s / 2 + 1 : ℕ) : ℤ) else -(m s ω : ℤ))
              (if s % 2 = 0 then (m s ω : ℤ) else -((s / 2 + 1 : ℕ) : ℤ))
              ((s / 2 + 1 : ℕ) : ℝ)) :
    ∃ hq' : (∀ j : ℤ, grid.Adj ((fun j : ℤ => Q j.natAbs ω j) j)
        ((fun j : ℤ => Q j.natAbs ω j) (j + 1))),
      Q (0 : ℤ).natAbs ω 0 = (0 : ℤ × ℤ) ∧ Function.Injective (fun j : ℤ => Q j.natAbs ω j) ∧
        IsBigeodesic ω (fun j : ℤ => Q j.natAbs ω j) ∧
        HasBlockBounds ω (fun j : ℤ => Q j.natAbs ω j) hq' := by
  have hadj : ∀ s j, grid.Adj (Q s ω j) (Q s ω (j + 1)) := fun s j =>
    (hn s).2.1.choose j
  exact exists_line_of_nestedLines ω 0 (fun s => Q s ω) (fun s => m s ω) hadj
    (fun s => (hn s).2.1.choose_spec.1) (fun s => (hn s).2.1.choose_spec.2.1)
    (fun s => (hn s).2.1.choose_spec.2.2) (fun s => (hn s).1) (fun s => (hn s).2.2.1)
    (fun s s' hss' => by
      obtain ⟨_, hb⟩ := (hn s).2.2.2 s' hss'
      exact hb)
    (fun j : ℤ => Q j.natAbs ω j) (fun j => rfl)

/-- Transport of the conclusion of `lem:oneblock` for a line of `θ_z ω` to the translated line of
`ω` (`latticeShift_line_iff`). -/
theorem lineSelectionAux_translate {ω : Config} {z : ℤ × ℤ} {q : ℤ → ℤ × ℤ}
    (hq : ∀ j : ℤ, grid.Adj (q j) (q (j + 1)))
    (h0 : q 0 = 0) (hinj : Function.Injective q) (hbi : IsBigeodesic (latticeShift z ω) q)
    (hbb : HasBlockBounds (latticeShift z ω) q hq) :
    (fun j => q j + z) 0 = z ∧ Function.Injective (fun j => q j + z) ∧
      IsBigeodesic ω (fun j => q j + z) ∧
      ∃ hq' : (∀ j : ℤ, grid.Adj (q j + z) (q (j + 1) + z)),
        HasBlockBounds ω (fun j => q j + z) hq' := by
  have hL := latticeShift_line_iff ω z
  have hq' : ∀ j : ℤ, grid.Adj (q j + z) (q (j + 1) + z) := fun j =>
    (lineShift_adj_iff z _ _).2 (hq j)
  refine ⟨by simp [h0], fun a b hab => hinj (add_right_cancel hab), (hL.1 q).1 hbi, hq', ?_⟩
  intro k hk
  obtain ⟨⟨m₁, hm₁, hb₁⟩, m₂, hm₂, hb₂⟩ := hbb k hk
  exact ⟨⟨m₁, hm₁, (hL.2.1 q hq hq' _ _ _).1 hb₁⟩, m₂, hm₂, (hL.2.1 q hq hq' _ _ _).1 hb₂⟩

end AhlbergHoffman.A2.EndBoundary
