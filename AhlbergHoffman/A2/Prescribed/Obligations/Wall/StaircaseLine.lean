/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.StaircaseLineAux

/-!
# The staircase is a proper simple line
Part II, Section 3.1 (the staircase, a coordinate-monotone repetition of a period word, is a proper simple line).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The staircase is a proper simple line** (Part II, Section 3.1). For a period word `w` and a base
point `x`, the staircase `n ↦ staircaseLine x w n` is a two-sided infinite simple nearest-neighbour path of the square
lattice. It moves at unit speed for the `ℓ¹` distance, so two of its vertices are adjacent in the lattice only when
their indices differ by one (it has no chords), and it is column-finite, or column-finite after a quarter turn (when
`w.sum = (0, ±1)`). -/
theorem staircaseLine_isLine (x : ℤ × ℤ) (w : List (ℤ × ℤ)) (hw : IsPeriodWord w) :
    Planar.IsLine Planar.squareLattice (staircaseLine x w) ∧
      (∀ m n : ℤ, |(staircaseLine x w n).1 - (staircaseLine x w m).1| +
          |(staircaseLine x w n).2 - (staircaseLine x w m).2| = |n - m|) ∧
      (∀ m n : ℤ, Planar.squareLattice.Adj (staircaseLine x w m) (staircaseLine x w n) →
        n = m + 1 ∨ m = n + 1) ∧
      (Planar.ColumnFinite (staircaseLine x w) ∨
        Planar.ColumnFinite (fun n => Planar.rot90 (staircaseLine x w n))) := by
  have hne : w ≠ [] := hw.ne_nil
  have hl1 := staircaseLine_l1 (x := x) hw
  have hL : (0 : ℤ) < (w.length : ℤ) := by exact_mod_cast List.length_pos_iff.mpr hne
  refine ⟨⟨?_, ?_⟩, hl1, ?_, ?_⟩
  · intro n
    rw [Planar.squareLattice_adj, abs_sub_comm, abs_sub_comm (staircaseLine x w n).2, hl1 n (n + 1)]
    simp
  · intro m n h
    have h0 : |n - m| = 0 := by rw [← hl1 m n, h]; simp
    have := abs_eq_zero.mp h0
    omega
  · intro m n hadj
    rw [Planar.squareLattice_adj, abs_sub_comm, abs_sub_comm (staircaseLine x w m).2, hl1 m n] at hadj
    rcases (abs_eq (zero_le_one' ℤ)).mp hadj with h | h <;> omega
  · by_cases h1 : w.sum.1 = 0
    · right
      have h2 : w.sum.2 ≠ 0 := by
        intro h2
        have := hw.isPrimitiveVec
        unfold IsPrimitiveVec at this
        rw [h1, h2] at this
        simp at this
      intro M
      refine finite_level_of_periodic (fun n => -(staircaseLine x w n).2) (w.length : ℤ) hL
        (-w.sum.2) (neg_ne_zero.2 h2) ?_ ?_ M
      · intro m n
        have h := hl1 m n
        have h' := abs_nonneg ((staircaseLine x w n).1 - (staircaseLine x w m).1)
        rw [show -(staircaseLine x w n).2 - -(staircaseLine x w m).2 =
          -((staircaseLine x w n).2 - (staircaseLine x w m).2) by ring, abs_neg]
        linarith
      · intro k
        simp only [staircaseLine_zero, staircaseLine_mul hne k, Prod.snd_add, Prod.smul_snd,
          smul_eq_mul]
        ring
    · left
      intro M
      refine finite_level_of_periodic (fun n => (staircaseLine x w n).1) (w.length : ℤ) hL
        w.sum.1 h1 ?_ ?_ M
      · intro m n
        have h := hl1 m n
        have h' := abs_nonneg ((staircaseLine x w n).2 - (staircaseLine x w m).2)
        linarith
      · intro k
        simp only [staircaseLine_zero, staircaseLine_mul hne k, Prod.fst_add, Prod.smul_fst,
          smul_eq_mul]

end AhlbergHoffman.A2.Prescribed
