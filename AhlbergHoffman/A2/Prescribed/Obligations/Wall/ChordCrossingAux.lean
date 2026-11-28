/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice

/-!
# Auxiliary lemmas for the chord-crossing reduction

The quarter turn carries the right side of a line to the right side of the turned line.
-/

public section

namespace AhlbergHoffman.A2.Prescribed

open AhlbergHoffman

/-- A quarter turn carries the right side of a line to the right side of the turned line. -/
theorem chordCrossing_isRightOf_rot90_iff {ℓ : ℤ → ℤ × ℤ}
    (hℓ : ∀ n, Planar.squareLattice.Adj (ℓ n) (ℓ (n + 1))) {z : ℤ × ℤ} :
    Planar.IsRightOf (fun n => Planar.rot90 (ℓ n)) (Planar.rot90 z) ↔ Planar.IsRightOf ℓ z := by
  have h1 : ∀ n, Planar.squareLattice.Adj (ℓ (-n)) (ℓ (-(n + 1))) := fun n => by
    have e : -(n + 1) + 1 = -n := by omega
    have := hℓ (-(n + 1))
    rw [e] at this
    exact this.symm
  rw [← Planar.isLeftOf_neg_iff (ℓ := fun n => Planar.rot90 (ℓ n)),
    ← Planar.isLeftOf_neg_iff (ℓ := ℓ)]
  exact Planar.isLeftOf_rot90_iff (ℓ := fun n => ℓ (-n)) h1

theorem chordCrossing_rot90Hom_apply (x : ℤ × ℤ) : Planar.rot90Hom x = Planar.rot90 x := rfl

/-- The image of a walk under the quarter turn. -/
def chordCrossingRotWalk {x y : ℤ × ℤ} (P : Planar.squareLattice.Walk x y) :
    Planar.squareLattice.Walk (Planar.rot90 x) (Planar.rot90 y) :=
  (P.map Planar.rot90Hom).copy (chordCrossing_rot90Hom_apply x) (chordCrossing_rot90Hom_apply y)

/-- The vertices of the turned walk are the turned vertices. -/
theorem chordCrossingRotWalk_mem_support {x y : ℤ × ℤ} (P : Planar.squareLattice.Walk x y)
    {v : ℤ × ℤ} :
    v ∈ (chordCrossingRotWalk P).support ↔ ∃ w ∈ P.support, Planar.rot90 w = v := by
  unfold chordCrossingRotWalk
  rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map]
  rfl

end AhlbergHoffman.A2.Prescribed
