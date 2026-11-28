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
public import AhlbergHoffman.Infra.Planar.LineWinding
import AhlbergHoffman.Ordinary.Obligations.Differences.ChordSeparationAuxGeometry

/-!
# Separating chords meet the other walk

Source: Part I, Section 7 ("Two paths in a closed disk joining alternating distinct boundary points must meet", lattice form).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Separating chords meet the other walk** (Part I, Section 7). Let `ℓ` be a simple lattice line meeting each
column finitely often, in which sites adjacent in the lattice are consecutive. Let `S` be a simple path from `ℓ m` to
`ℓ m'` (`m < m'`), with interior off `ℓ`, lying in the closure of the left side of `ℓ`. Every walk `Q` in that closed
left side from `ℓ j` to `ℓ l` such that exactly one of `j, l` lies strictly between `m` and `m'` meets `S`. -/
theorem exists_mem_support_of_separating_chord {ℓ : ℤ → ℤ × ℤ} (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hc : Planar.ColumnFinite ℓ)
    (hchord : ∀ m n, Planar.squareLattice.Adj (ℓ m) (ℓ n) → n = m + 1 ∨ m = n + 1) {m m' j l : ℤ}
    (hmm' : m < m') (hjl : (m < j ∧ j < m') ↔ ¬ (m < l ∧ l < m'))
    (S : Planar.squareLattice.Walk (ℓ m) (ℓ m')) (hS : S.IsPath)
    (hSint : ∀ v ∈ S.support, v ∈ Set.range ℓ → v = ℓ m ∨ v = ℓ m')
    (hSleft : ∀ v ∈ S.support, v ∈ Set.range ℓ ∨ Planar.IsLeftOf ℓ v)
    (Q : Planar.squareLattice.Walk (ℓ j) (ℓ l))
    (hQ : ∀ v ∈ Q.support, v ∈ Set.range ℓ ∨ Planar.IsLeftOf ℓ v) :
    ∃ v, v ∈ S.support ∧ v ∈ Q.support := by
  classical
  by_cases hj : m < j ∧ j < m'
  · exact ChordSeparation.separation_from_inside S hℓ hc hchord hmm' hS hSint hSleft
      hj (hjl.mp hj) Q hQ
  · have hl : m < l ∧ l < m' := by
      by_contra hl
      exact hj (hjl.mpr hl)
    obtain ⟨v, hvS, hvQ⟩ :=
      ChordSeparation.separation_from_inside S hℓ hc hchord hmm' hS hSint hSleft
        hl hj Q.reverse (by
          intro v hv
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
          exact hQ v hv)
    exact ⟨v, hvS, by
      simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hvQ⟩

end AhlbergHoffman.Ordinary
