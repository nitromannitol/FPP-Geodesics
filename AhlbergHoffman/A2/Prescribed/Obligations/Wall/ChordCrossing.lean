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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.ChordCrossingColumns
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.ChordCrossingAux

/-!
# Interleaved chords of a chord-free line meet, general position
Part II, Section 3.1 (proof of (3.1); a staircase with period (0, +-1) is a vertical line).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Interleaved chords of a chord-free line meet, general position** (Part II, Section 3.1). The
statement of `exists_mem_support_of_interleaved_chords_columnFinite` for a line that is column-finite or becomes column-finite after a quarter
turn (the vertical staircase). -/
theorem exists_mem_support_of_interleaved_chords (ℓ : ℤ → ℤ × ℤ)
    (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hcf : Planar.ColumnFinite ℓ ∨ Planar.ColumnFinite (fun n => Planar.rot90 (ℓ n)))
    (hchord : ∀ m n : ℤ, Planar.squareLattice.Adj (ℓ m) (ℓ n) → n = m + 1 ∨ m = n + 1)
    {p q p' q' : ℤ} (hpq : p < q) (hqp' : q < p') (hp'q' : p' < q')
    (P : Planar.squareLattice.Walk (ℓ p) (ℓ p')) (Q : Planar.squareLattice.Walk (ℓ q) (ℓ q'))
    (hP : ∀ v ∈ P.support, v ∈ Set.range ℓ → v = ℓ p ∨ v = ℓ p')
    (hQ : ∀ v ∈ Q.support, v ∈ Set.range ℓ → v = ℓ q ∨ v = ℓ q')
    (hPr : ∀ v ∈ P.support, v ∈ Set.range ℓ ∨ Planar.IsRightOf ℓ v)
    (hQr : ∀ v ∈ Q.support, v ∈ Set.range ℓ ∨ Planar.IsRightOf ℓ v) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  rcases hcf with hc | hc
  · exact exists_mem_support_of_interleaved_chords_columnFinite ℓ hℓ hc hchord hpq hqp' hp'q' P Q
      hP hQ hPr hQr
  · have hℓ' : Planar.IsLine Planar.squareLattice (fun n => Planar.rot90 (ℓ n)) :=
      ⟨fun n => Planar.rot90_adj_iff.2 (hℓ.adj n),
        fun a b hab => hℓ.injective (Planar.rot90_injective hab)⟩
    have hchord' : ∀ m n : ℤ, Planar.squareLattice.Adj (Planar.rot90 (ℓ m))
        (Planar.rot90 (ℓ n)) → n = m + 1 ∨ m = n + 1 := fun m n h =>
      hchord m n (Planar.rot90_adj_iff.1 h)
    have hrange : ∀ w : ℤ × ℤ, Planar.rot90 w ∈ Set.range (fun n => Planar.rot90 (ℓ n)) ↔
        w ∈ Set.range ℓ := fun w => by
      constructor
      · rintro ⟨m, hm⟩; exact ⟨m, Planar.rot90_injective hm⟩
      · rintro ⟨m, rfl⟩; exact ⟨m, rfl⟩
    have key := exists_mem_support_of_interleaved_chords_columnFinite
      (fun n => Planar.rot90 (ℓ n)) hℓ' hc hchord' hpq hqp' hp'q'
      (chordCrossingRotWalk P) (chordCrossingRotWalk Q)
      (fun v hv hvr => by
        rw [chordCrossingRotWalk_mem_support] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        rcases hP w hw ((hrange w).1 hvr) with h | h
        · exact Or.inl (congrArg Planar.rot90 h)
        · exact Or.inr (congrArg Planar.rot90 h))
      (fun v hv hvr => by
        rw [chordCrossingRotWalk_mem_support] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        rcases hQ w hw ((hrange w).1 hvr) with h | h
        · exact Or.inl (congrArg Planar.rot90 h)
        · exact Or.inr (congrArg Planar.rot90 h))
      (fun v hv => by
        rw [chordCrossingRotWalk_mem_support] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        rcases hPr w hw with h | h
        · exact Or.inl ((hrange w).2 h)
        · exact Or.inr ((chordCrossing_isRightOf_rot90_iff hℓ.adj).2 h))
      (fun v hv => by
        rw [chordCrossingRotWalk_mem_support] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        rcases hQr w hw with h | h
        · exact Or.inl ((hrange w).2 h)
        · exact Or.inr ((chordCrossing_isRightOf_rot90_iff hℓ.adj).2 h))
    obtain ⟨v, hvP, hvQ⟩ := key
    rw [chordCrossingRotWalk_mem_support] at hvP hvQ
    obtain ⟨a, ha, rfl⟩ := hvP
    obtain ⟨b, hb, hab⟩ := hvQ
    exact ⟨a, ha, (Planar.rot90_injective hab) ▸ hb⟩

end AhlbergHoffman.A2.Prescribed
