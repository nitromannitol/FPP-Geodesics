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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.AlternatingWalksAux

/-!
# Alternating walks in a closed side of a staircase meet
Part II, (3.1) ("the two minimizing paths on the left meet", also if they visit the staircase elsewhere).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Alternating walks in a closed side of a staircase meet** (Part II, Section 3.1). Let `ℓ` be a
proper simple chord-free line of the square lattice (column-finite or column-finite after a quarter turn) and `S` its
closed left side or its closed right side. If `a < b < c < d`, a walk `P` inside `S` from `ℓ a` to `ℓ c` and a walk `Q`
inside `S` from `ℓ b` to `ℓ d` have a common vertex. -/
theorem exists_mem_support_of_alternating (ℓ : ℤ → ℤ × ℤ) (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hcf : Planar.ColumnFinite ℓ ∨ Planar.ColumnFinite (fun n => Planar.rot90 (ℓ n)))
    (hchord : ∀ m n : ℤ, Planar.squareLattice.Adj (ℓ m) (ℓ n) → n = m + 1 ∨ m = n + 1)
    (S : Set (ℤ × ℤ)) (hS : S = closedLeftSide ℓ ∨ S = closedRightSide ℓ) {a b c d : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (P : grid.Walk (ℓ a) (ℓ c)) (Q : grid.Walk (ℓ b) (ℓ d))
    (hP : ∀ v ∈ P.support, v ∈ S) (hQ : ∀ v ∈ Q.support, v ∈ S) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  have hg : grid = Planar.squareLattice := Planar.squareLattice_eq_fromRel.symm
  obtain ⟨v, hv1, hv2⟩ := alternating_meet_closed_side hℓ hcf hchord hS hab hbc hcd
    (P.mapLe (le_of_eq hg)) (Q.mapLe (le_of_eq hg))
    (fun v hv => hP v (by rwa [SimpleGraph.Walk.support_mapLe_eq_support] at hv))
    (fun v hv => hQ v (by rwa [SimpleGraph.Walk.support_mapLe_eq_support] at hv))
  exact ⟨v, by rwa [SimpleGraph.Walk.support_mapLe_eq_support] at hv1,
    by rwa [SimpleGraph.Walk.support_mapLe_eq_support] at hv2⟩

end AhlbergHoffman.A2.Prescribed
