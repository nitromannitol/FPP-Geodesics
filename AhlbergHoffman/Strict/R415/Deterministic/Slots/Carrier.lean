/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P1.Coding.FiniteWalk
public import AhlbergHoffman.Bridge.Shift
import AhlbergHoffman.R418.Basic.Plane
import Mathlib.Tactic.Module

/-! # Measure-free paths of slots and transitions

These are the forward physical candidates for a slot, and the finite lattice walk that
realizes a link competitor (an edge is assigned by its midpoint). Every measurability
statement is omitted. Roads are `ParametrizedWalk`s, paths are finite lattice walks and
nothing here refers to a probability measure.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Deterministic.Slots

/-! ### Edge midpoints -/

/-- The midpoint of an unordered lattice edge; it does not depend on an orientation. -/
def edgeMidpoint (e : Edge) : Plane :=
  Sym2.lift ⟨fun x y => (1 / 2 : ℝ) • (toPlane x + toPlane y),
    fun x y => by dsimp only; rw [add_comm]⟩ e.1

theorem edgeMidpoint_mk (x y : ℤ × ℤ) (h : grid.Adj x y) :
    edgeMidpoint ⟨s(x, y), h⟩ = (1 / 2 : ℝ) • (toPlane x + toPlane y) := rfl

/-- A lattice translation moves every edge midpoint by the same vector. -/
theorem edgeMidpoint_translate (e : Edge) (z : ℤ × ℤ) :
    edgeMidpoint (Bridge.edgeShift z e) = edgeMidpoint e + toPlane z := by
  obtain ⟨⟨x, y⟩, he⟩ := Quot.exists_rep e.1
  change s(x, y) = e.1 at he
  have hxy : grid.Adj x y := by
    change s(x, y) ∈ grid.edgeSet
    rw [he]
    exact e.2
  have heq : e = ⟨s(x, y), hxy⟩ := Subtype.ext he.symm
  subst e
  change (1 / 2 : ℝ) • (toPlane (x + z) + toPlane (y + z)) =
    (1 / 2 : ℝ) • (toPlane x + toPlane y) + toPlane z
  rw [R418.toPlane_add, R418.toPlane_add]
  module

/-! ### Finite walks and the physical link class -/

/-- The point at fraction `θ` of the `k`-th edge of a finite lattice walk. -/
def finiteWalkPoint {x y : ℤ × ℤ} (p : grid.Walk x y) (k : Fin p.length)
    (θ : unitInterval) : Plane :=
  (1 - (θ : ℝ)) • toPlane (p.getVert k) + (θ : ℝ) • toPlane (p.getVert ((k : ℕ) + 1))

/-- The chronological order of two points of a finite walk. -/
def InTraversalOrder {m : ℕ} (k l : Fin m) (θ φ : unitInterval) : Prop :=
  k < l ∨ k = l ∧ θ ≤ φ

/-- A vertex-ended physical link: a finite lattice walk from an occurrence of the left wall
to an occurrence of the right wall, every point of which lies in the horizontal band and
the padded strip, with the all-pairs horizontal drawdown bound in traversal order. -/
structure LinkCompetitor (leftWall rightWall : ParametrizedWalk)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n row L U band back : ℝ) where
  leftOccurrence : ℤ
  rightOccurrence : ℤ
  path : grid.Walk (leftWall.1.1 leftOccurrence) (rightWall.1.1 rightOccurrence)
  positive_length : 0 < path.length
  band_bound : ∀ (k : Fin path.length) (θ : unitInterval),
    |frame ((1 / n) • finiteWalkPoint path k θ) 1 - row| ≤ band
  strip_bound : ∀ (k : Fin path.length) (θ : unitInterval),
    L - back ≤ frame ((1 / n) • finiteWalkPoint path k θ) 0 ∧
      frame ((1 / n) • finiteWalkPoint path k θ) 0 ≤ U + back
  drawdown : ∀ (k l : Fin path.length) (θ φ : unitInterval), InTraversalOrder k l θ φ →
    frame ((1 / n) • finiteWalkPoint path k θ) 0 - back ≤
      frame ((1 / n) • finiteWalkPoint path l φ) 0

/-- Edge points of a finite occurrence portion are points of the original road. -/
theorem finiteWalkPoint_occurrenceWalk (R : ParametrizedWalk) (i : ℤ) (m : ℕ)
    (k : Fin (P1.occurrenceWalk R i m).length) (θ : unitInterval) :
    finiteWalkPoint (P1.occurrenceWalk R i m) k θ = walkPoint R ((i : ℝ) + k + θ) := by
  have hk : (k : ℕ) < m := by simpa only [P1.occurrenceWalk_length] using k.2
  simp only [finiteWalkPoint,
    P1.occurrenceWalk_getVert R i m k hk.le,
    P1.occurrenceWalk_getVert R i m ((k : ℕ) + 1) (by omega)]
  have hi : (i : ℝ) + (k : ℕ) + (θ : ℝ) = ((i + (k : ℕ) : ℤ) : ℝ) + θ := by
    simp only [Int.cast_add, Int.cast_natCast]
  rw [hi, P1.walkPoint_on_edge]
  simp only [Nat.cast_add, Nat.cast_one, add_assoc]

/-! ### Forward portions of a road -/

/-- The actual forward walk of a road between two occurrence indices. -/
def forwardPortion (R : ParametrizedWalk) (i j : ℤ) (hij : i ≤ j) :
    grid.Walk (R.1.1 i) (R.1.1 j) :=
  (P1.occurrenceWalk R i (j - i).toNat).copy rfl
    (by
      have he : i + ((j - i).toNat : ℤ) = j := by
        rw [Int.toNat_of_nonneg (sub_nonneg.mpr hij)]
        omega
      exact congrArg R.1.1 he)

theorem forwardPortion_length (R : ParametrizedWalk) (i j : ℤ) (hij : i ≤ j) :
    (forwardPortion R i j hij).length = (j - i).toNat := by
  rw [forwardPortion, SimpleGraph.Walk.length_copy, P1.occurrenceWalk_length]

/-- A strict increase of the nominal clock forces forward occurrence order;
pauses and repeated visits are allowed. -/
theorem occurrence_le_of_clock_le (R : ParametrizedWalk) {i j : ℤ}
    (hij : R.1.2 i < R.1.2 j) : i ≤ j := by
  by_contra hh
  have hji : (j : ℝ) ≤ i := by exact_mod_cast (le_of_not_ge hh)
  exact hij.not_ge (P1.clock_monotone R hji)

end AhlbergHoffman.Strict.R415.Deterministic.Slots
