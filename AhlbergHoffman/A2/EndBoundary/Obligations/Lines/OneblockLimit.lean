/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockLimitAux

/-!
# The limit of nested lines
Part IV, Section 2.1 ("The resulting nested compact sections have a common line with all the bounds").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **The limit of nested lines** (Part IV, Section 2.1). Let `Q s` be injective bigeodesics
through `o` that agree on growing windows (`Q (s+1) j = Q s j` for `|j| ≤ s + 1`) and such that the block of stage
`s` (positive arm for even `s`, negative arm for odd `s`, with `k = s / 2 + 1` and the interval end `m s ≥ k`) holds for
`Q s'` at every later stage `s' ≥ s`. Then `q j := Q |j| j` is an injective bigeodesic through `o` with the block
bounds of `lem:oneblock`. -/
theorem exists_line_of_nestedLines (ω : Config) (o : ℤ × ℤ) (Q : ℕ → ℤ → ℤ × ℤ) (m : ℕ → ℕ)
    (hadj : ∀ s j, grid.Adj (Q s j) (Q s (j + 1))) (h0 : ∀ s, Q s 0 = o)
    (hinj : ∀ s, Function.Injective (Q s)) (hbi : ∀ s, IsBigeodesic ω (Q s))
    (hkm : ∀ s, s / 2 + 1 ≤ m s)
    (hagree : ∀ (s : ℕ) (j : ℤ), |j| ≤ (s : ℤ) + 1 → Q (s + 1) j = Q s j)
    (hblock : ∀ s s' : ℕ, s ≤ s' → BlockTest ω (Q s') (hadj s')
      (if s % 2 = 0 then ((s / 2 + 1 : ℕ) : ℤ) else -(m s : ℤ))
      (if s % 2 = 0 then (m s : ℤ) else -((s / 2 + 1 : ℕ) : ℤ)) ((s / 2 + 1 : ℕ) : ℝ))
    (q : ℤ → ℤ × ℤ) (hq : ∀ j : ℤ, q j = Q j.natAbs j) :
    ∃ hq' : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
      q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ HasBlockBounds ω q hq' := by
  have hq' : ∀ j : ℤ, grid.Adj (q j) (q (j + 1)) := oneblockLimit_adj Q hadj hagree q hq
  refine ⟨hq', ?_, oneblockLimit_injective Q hinj hagree q hq,
    oneblockLimit_isBigeodesic ω Q hbi hagree hadj q hq, ?_⟩
  · rw [hq 0]
    exact h0 _
  · intro k hk
    constructor
    · refine ⟨m (2 * (k - 1)), ?_, oneblockLimit_blockTest ω Q hadj hagree q hq (2 * (k - 1))
        (k : ℤ) (m (2 * (k - 1)) : ℤ) (k : ℝ) fun s' hs' => ?_⟩
      · have := hkm (2 * (k - 1))
        omega
      · have h := hblock (2 * (k - 1)) s' hs'
        have hpar : 2 * (k - 1) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte] at h
        have e : 2 * (k - 1) / 2 + 1 = k := by omega
        rw [e] at h
        exact h
    · refine ⟨m (2 * (k - 1) + 1), ?_, oneblockLimit_blockTest ω Q hadj hagree q hq
        (2 * (k - 1) + 1) (-(m (2 * (k - 1) + 1) : ℤ)) (-(k : ℤ)) (k : ℝ) fun s' hs' => ?_⟩
      · have := hkm (2 * (k - 1) + 1)
        omega
      · have h := hblock (2 * (k - 1) + 1) s' hs'
        have hpar : ¬ (2 * (k - 1) + 1) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte] at h
        have e : (2 * (k - 1) + 1) / 2 + 1 = k := by omega
        rw [e] at h
        exact h

end AhlbergHoffman.A2.EndBoundary
