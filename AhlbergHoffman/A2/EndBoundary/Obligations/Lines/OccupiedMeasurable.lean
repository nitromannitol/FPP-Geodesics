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
public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux
public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim

/-!
# Occupation of a fixed vertex is a Borel event
Part IV, Section 1 (the existence of a bigeodesic through a vertex is a Borel event; "a vertex is occupied if a bigeodesic visits it").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **Occupation of a fixed vertex is a Borel event** (Part IV, Section 1). -/
theorem measurableSet_isOccupied (o : ℤ × ℤ) : MeasurableSet {ω : Config | IsOccupied ω o} := by
  have key : {ω : Config | IsOccupied ω o} =
      {ω : Config | (AhlbergHoffman.Bigeo.Part2.codeSet o ω).Nonempty} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, hinj, hg, j, rfl⟩
      have hg' : IsBigeodesic ω (fun i : ℤ => g (i + j)) := fun i => by
        have h := hg (j + i)
        have e : (fun k : ℕ => g (j + i + k)) = fun k : ℕ => g (i + k + j) :=
          funext fun k => by congr 1; ring
        rw [e] at h
        exact h
      obtain ⟨ξ, hξ⟩ := AhlbergHoffman.Bigeo.Part2.exists_code
        ((AhlbergHoffman.Bigeo.Part2.isBigeodesic_iff ω _).1 hg').1
      refine ⟨ξ, ?_, ?_⟩
      · have : Function.Injective (fun i : ℤ => g (i + j)) := fun a b h => by
          simpa using hinj h
        simp only [zero_add] at hξ
        rw [← hξ]
        exact this
      · simp only [zero_add] at hξ
        rw [← hξ]
        exact hg'
    · rintro ⟨ξ, hinj, hg⟩
      exact ⟨AhlbergHoffman.Bigeo.Part2.decode o ξ, hinj, hg,
        0, AhlbergHoffman.Bigeo.Part2.decode_zero o ξ⟩
  rw [key]
  exact AhlbergHoffman.Bigeo.Part1.measurableSet_nonempty_of_isFClosed
    (AhlbergHoffman.Bigeo.Part2.isFClosed_codeSet o)

end AhlbergHoffman.A2.EndBoundary
