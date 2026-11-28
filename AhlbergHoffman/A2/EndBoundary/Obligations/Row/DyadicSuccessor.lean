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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.LastSite
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.DyadicSuccessorAux

/-!
# Dyadic successors of retained row sites
Part IV, Section 6 (the retained set is stationary; for each dyadic cell its retained sites are empty or unbounded above; the next retained site j_d(i) exists and tends to infinity with d).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **Dyadic successors of retained row sites** (Part IV, Section 6). Let `d` be a
Borel, almost surely covariant direction field, `U` a set of directions and `κ m` Borel cell indices of depth `m` that
separate points of `U` for large depth. Call an occupied row site `iτ` *retained* if its direction lies in `U` and no later
occupied row site has the same direction. Almost surely: for every retained `i` and every depth `m` some later retained
site lies in the same cell of depth `m` (the retained sites of a deterministic cell are empty or unbounded above), and
for every `N` the later retained sites up to `N` lie in a different cell once `m` is large. -/
theorem ae_rowRetained_successor (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (d : Config → ℤ × ℤ → Plane) (hdm : ∀ z, Measurable fun ω => d ω z)
    (hdc : ∀ᵐ ω ∂P, ∀ w z : ℤ × ℤ, IsOccupied ω (z + w) → d (latticeShift w ω) z = d ω (z + w))
    (τ : ℤ × ℤ) (U : Set Plane) (hUm : MeasurableSet U) (κ : ℕ → Plane → ℕ) (hκm : ∀ m, Measurable (κ m))
    (hκsep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ D : ℕ, ∀ m ≥ D, κ m u ≠ κ m v)
    (Ret : Config → ℤ → Prop)
    (hRet : ∀ ω i, Ret ω i ↔ IsOccupied ω (i • τ) ∧ d ω (i • τ) ∈ U ∧
      ∀ l : ℤ, i < l → IsOccupied ω (l • τ) → d ω (l • τ) ≠ d ω (i • τ)) :
    ∀ᵐ ω ∂P,
      (∀ (i : ℤ) (m : ℕ), Ret ω i →
        ∃ j : ℤ, i < j ∧ Ret ω j ∧ κ m (d ω (j • τ)) = κ m (d ω (i • τ))) ∧
      ∀ i N : ℤ, Ret ω i → ∃ D : ℕ, ∀ m ≥ D, ∀ j : ℤ, i < j → j ≤ N → Ret ω j →
        κ m (d ω (j • τ)) ≠ κ m (d ω (i • τ)) := by
  have hlast : ∀ᵐ ω ∂P, ∀ m c : ℕ, ∀ i ∈ {i : ℤ | Ret ω i ∧ κ m (d ω (i • τ)) = c},
      ∃ j ∈ {i : ℤ | Ret ω i ∧ κ m (d ω (i • τ)) = c}, i < j := by
    rw [ae_all_iff]
    intro m
    rw [ae_all_iff]
    intro c
    refine ae_no_last_site_of_stationary P hP τ
      (fun ω => {i : ℤ | Ret ω i ∧ κ m (d ω (i • τ)) = c}) (fun i => ?_) (fun k => ?_)
    · exact (dyadicSuccessor_measurableSet_cell d hdm τ U hUm κ hκm Ret hRet i m c).nullMeasurableSet
    · filter_upwards [hdc] with ω hω
      ext i
      have h := dyadicSuccessor_ret_shift d τ U Ret hRet ω hω k i
      simp only [mem_ofPred_eq, mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        have h3 := h.1.1 h1
        exact ⟨h3, by rw [← h.2 h3]; exact h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h.1.2 h1, by rw [h.2 h1]; exact h2⟩
  filter_upwards [hlast] with ω h1
  refine ⟨fun i m hi => ?_, fun i N hi =>
    dyadicSuccessor_exists_depth d τ U κ hκsep Ret hRet ω i N hi⟩
  obtain ⟨j, ⟨hj, hjc⟩, hij⟩ := h1 m (κ m (d ω (i • τ))) i ⟨hi, rfl⟩
  exact ⟨j, hij, hj, hjc⟩

end AhlbergHoffman.A2.EndBoundary
