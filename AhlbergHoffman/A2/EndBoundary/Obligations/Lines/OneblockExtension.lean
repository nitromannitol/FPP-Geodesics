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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockCount
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockExtensionAux

/-!
# Every feasible prescription extends by one more block bound
Part IV, Section 2.1 (lem:oneblock: "J_0 holds by ordinary minimization. For an integer target k, take a level h with h delta >= k. Count the prescriptions, roots and levels").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **Every feasible prescription extends by one more block bound** (Part IV, Section 2.1).
Almost surely, simultaneously for every root `o`, every prescription (finite set `S` of prescribed vertices and list
`Bs` of integer bounds), every sign and every `k`: if the prescription is feasible, then for some `m ≥ k` it stays
feasible together with the block test of bound `k` on `q^σ[k, m]`. -/
theorem ae_exists_oneblock_extension (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, ∀ (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ))) (Bs : List (ℤ × ℤ × ℕ)), (∀ b ∈ Bs, b.1 ≤ b.2.1) →
      ∀ (pos : Bool) (k : ℕ),
      (∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
        q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
          ∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) →
      ∃ m : ℕ, k ≤ m ∧ ∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
        q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
          (∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
          BlockTest ω q hq (if pos then (k : ℤ) else -(m : ℤ)) (if pos then (m : ℤ) else -(k : ℤ))
            (k : ℝ) := by
  obtain ⟨δ, hδ, hcount⟩ := ae_oneblockLevel_subset_succ P hP
  refine ae_all_iff.2 fun o => ae_all_iff.2 fun S => ae_all_iff.2 fun Bs => ?_
  by_cases hBs : ∀ b ∈ Bs, b.1 ≤ b.2.1
  · simp only [eq_true hBs, true_implies]
    refine ae_all_iff.2 fun pos => ae_all_iff.2 fun k => ?_
    filter_upwards [hcount o S Bs hBs pos k (oneblockExtensionLevel o S Bs pos k δ) fun _ => rfl]
      with ω hω hfeas
    exact oneblockExtension_of_level_chain ω o S Bs pos k δ hδ hω hfeas
  · exact Eventually.of_forall fun ω hh => absurd hh hBs

end AhlbergHoffman.A2.EndBoundary
