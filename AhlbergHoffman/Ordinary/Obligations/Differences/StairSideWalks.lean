/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Core.Staircase
import AhlbergHoffman.Ordinary.Obligations.Differences.StairSideWalksAux

/-!
# Three edge-disjoint walks on each side of a staircase

Source: Part I, Section 7 (three paths from 0 to Q on each side with disjoint edge sets, also when B = 0).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Three edge-disjoint walks on each side of a staircase** (Part I, Section 7). On each closed side `H` of the
staircase of `q = (a, b)` there are three walks from `0` to `Q = 4q` inside `H` with pairwise disjoint edge sets: the
staircase and two detours at distance two and three from it. -/
theorem exists_disjoint_walks_mem_stairSide (a : ℕ+) (b : ℕ) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) :
    ∃ γ : Fin 3 → grid.Walk (stairVertex a b 0) (stairVertex a b (4 * a + 4 * b)),
      (∀ i, ∀ v ∈ (γ i).support, v ∈ H) ∧ ∀ i j, i ≠ j → ∀ e ∈ (γ i).edges, e ∉ (γ j).edges := by
  have ha := a.pos
  have hab : (b : ℤ) ≤ a := by exact_mod_cast hb
  have hs : stairVertex a b 0 = (0, 0) := by
    simpa only [zero_mul] using stairVertex_period a b 0
  have ht : stairVertex a b (4 * a + 4 * b) = (4 * (a : ℤ), 4 * (b : ℤ)) := by
    simpa only [one_mul] using stairVertex_period a b 1
  rw [hs, ht, show grid = Planar.squareLattice from Planar.squareLattice_eq_fromRel.symm]
  rcases hH with rfl | rfl
  · refine ⟨StairSideWalksAux.walks (4 * a) (4 * b) (2 * a) (4 * b + 2) (4 * b + 3),
      ?_, StairSideWalksAux.walks_disjoint (by omega) (by omega) (by omega)
        (Or.inl ⟨rfl, rfl⟩)⟩
    intro i v hv
    exact StairSideWalksAux.locus_upper a b i
      (StairSideWalksAux.walks_support (by omega) (by omega) (by omega) i hv)
  · refine ⟨StairSideWalksAux.walks (4 * a) (4 * b) (2 * a) (-2) (-3),
      ?_, StairSideWalksAux.walks_disjoint (by omega) (by omega) (by omega)
        (Or.inr ⟨rfl, rfl⟩)⟩
    intro i v hv
    exact StairSideWalksAux.locus_lower a b i
      (StairSideWalksAux.walks_support (by omega) (by omega) (by omega) i hv)

end AhlbergHoffman.Ordinary
