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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.EndCollectionFillAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OccupiedMeasurable
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.LineShift

/-!
# The collection of the selected ends
Part IV, Section 2.1 ("Let H denote the countable collection of both ends of all selected lines, with the site and sign as indices. A translation permutes these indices and translates the representatives"); the collection is enumerated by `ℕ`, with unoccupied indices filled by an occupied site, and is covariant and measurable.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **The collection of the selected ends** (Part IV, Section 2.1). Let `H o s ω`, `B o s ω` be
Borel representatives and Busemann functions of the arm `s` of the line at `o`, almost surely represented ends at
occupied sites, coalescing with the arm, and translation covariant. Then there is a measurably enumerated,
translation covariant collection of represented ends with Busemann functions on the event that some site is occupied,
whose members are, up to coalescence, exactly the arms of the selected lines through occupied sites. -/
theorem exists_endCollection_of_armEnds (P : Measure Config) [IsProbabilityMeasure P]
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ)
    (H : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hHm : ∀ o s y k, Measurable fun ω => H o s ω y k) (hBm : ∀ o s x y, Measurable fun ω => B o s ω x y)
    (hHB : ∀ᵐ ω ∂P, ∀ (o : ℤ × ℤ) (s : ℤ), IsOccupied ω o → (s = 1 ∨ s = -1) →
        IsRepresentedEnd ω (H o s ω) ∧ IsBusemann ω (H o s ω 0) (B o s ω) ∧
        Coalesce (H o s ω 0) (fun k : ℕ => q ω o (s * k)))
    (hcov : ∀ᵐ ω ∂P, ∀ (z o : ℤ × ℤ) (s : ℤ), IsOccupied ω (o + z) → (s = 1 ∨ s = -1) →
        (∀ x k, H o s (latticeShift z ω) x k = H (o + z) s ω (x + z) k - z) ∧
        ∀ x y, B o s (latticeShift z ω) x y = B (o + z) s ω (x + z) (y + z)) :
    ∃ (H' : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B' : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ),
      IsEndCollection (P.restrict {ω | ∃ o, IsOccupied ω o}) H' B' ∧
      ∀ᵐ ω ∂P, (∃ o, IsOccupied ω o) →
        (∀ i, ∃ o s, IsOccupied ω o ∧ (s = 1 ∨ s = -1) ∧
          Coalesce (H' i ω 0) (fun k : ℕ => q ω o (s * k))) ∧
        ∀ o s, IsOccupied ω o → (s = 1 ∨ s = -1) → ∃ i, Coalesce (H' i ω 0) (fun k : ℕ => q ω o (s * k)) := by
  classical
  have hEm := endCollectionFill_measurableSet_exists
  refine ⟨endCollectionFillH H, endCollectionFillB B, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact endCollectionFillH_measurable H hHm
  · exact endCollectionFillB_measurable B hBm
  · rw [ae_restrict_iff' hEm]
    filter_upwards [hHB] with ω hω hωE i
    have h := hω _ (endCollectionFillSign (endCollectionFillIdx i).2)
      (endCollectionFillSite_occupied hωE (endCollectionFillIdx i).1) (endCollectionFillSign_cases _)
    exact ⟨h.1, h.2.1⟩
  · rw [ae_restrict_iff' hEm]
    filter_upwards [hcov] with ω hω hωE z i
    refine ⟨endCollectionFillIdx.symm ((endCollectionFillIdx i).1 - z, (endCollectionFillIdx i).2),
      fun x k => ?_⟩
    exact (endCollectionFill_cov_pt H B ω hωE hω z (by simp) (by simp)).1 x k
  · rw [ae_restrict_iff' hEm]
    filter_upwards [hcov] with ω hω hωE z j
    refine ⟨endCollectionFillIdx.symm ((endCollectionFillIdx j).1 + z, (endCollectionFillIdx j).2),
      fun x k => ?_⟩
    exact (endCollectionFill_cov_pt H B ω hωE hω z (i := endCollectionFillIdx.symm
      ((endCollectionFillIdx j).1 + z, (endCollectionFillIdx j).2)) (j := j) (by simp) (by simp)).1 x k
  · filter_upwards [hHB] with ω hω hωE
    refine ⟨fun i => ⟨endCollectionFillSite ω (endCollectionFillIdx i).1,
      endCollectionFillSign (endCollectionFillIdx i).2,
      endCollectionFillSite_occupied hωE _, endCollectionFillSign_cases _,
      (hω _ (endCollectionFillSign (endCollectionFillIdx i).2)
        (endCollectionFillSite_occupied hωE _) (endCollectionFillSign_cases _)).2.2⟩,
      fun o s ho hs => ?_⟩
    obtain ⟨b, rfl⟩ := endCollectionFillSign_exists hs
    refine ⟨endCollectionFillIdx.symm (o, b), ?_⟩
    have h := (hω o _ ho hs).2.2
    unfold endCollectionFillH
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [endCollectionFillSite_of_occupied ho]
    exact h

end AhlbergHoffman.A2.EndBoundary
