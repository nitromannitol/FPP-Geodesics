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
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockExtension
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockNested
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockLimit
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.LineShift
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.LineSelectionAux

/-!
# Lemma `lem:oneblock` and the selected lines
Part IV, Section 2.1 (sec:joining, lem:oneblock and the choice of q(o)).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **Lemma `lem:oneblock` and the selected lines** (Part IV, Section 2.1). Under
Assumption A2 there is a measurable, translation-covariant choice `q ω o` of an oriented line at every site such that,
almost surely, at every occupied site `o` the line `q ω o` is a bigeodesic through `o` (`q ω o 0 = o`) whose two arms
carry, for every `k ≥ 1`, an interval `q^σ[k, m]` passing the block test `eq:blocktest` with excess `k`. -/
theorem exists_lineSelection (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∃ q : Config → ℤ × ℤ → ℤ → ℤ × ℤ,
      (∀ o k, Measurable fun ω => q ω o k) ∧
      (∀ ω z o k, q (latticeShift z ω) o k = q ω (o + z) k - z) ∧
      ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → q ω o 0 = o ∧ Function.Injective (q ω o) ∧
        IsBigeodesic ω (q ω o) ∧ ∃ hq : ∀ k, grid.Adj (q ω o k) (q ω o (k + 1)), HasBlockBounds ω (q ω o) hq := by
  have hae := ae_exists_oneblock_extension P hP
  obtain ⟨Q, m, hQmeas, hQ⟩ := exists_measurable_nestedLines (0 : ℤ × ℤ)
    {ω : Config | ∀ (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ))) (Bs : List (ℤ × ℤ × ℕ)),
      (∀ b ∈ Bs, b.1 ≤ b.2.1) → ∀ (pos : Bool) (k : ℕ),
      (∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
        q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
          ∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) →
      ∃ m : ℕ, k ≤ m ∧ ∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
        q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
          (∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
          BlockTest ω q hq (if pos then (k : ℤ) else -(m : ℤ)) (if pos then (m : ℤ) else -(k : ℤ))
            (k : ℝ)}
    (fun ω hω S Bs hBs pos k hfeas => hω 0 S Bs hBs pos k hfeas)
  refine ⟨fun ω o k => Q k.natAbs (latticeShift o ω) k + o, ?_, ?_, ?_⟩
  · intro o k
    exact (measurable_of_countable (fun x : ℤ × ℤ => x + o)).comp
      ((hQmeas _ _).comp (measurable_latticeShift o))
  · intro ω z o k
    show Q k.natAbs (latticeShift o (latticeShift z ω)) k + o =
      Q k.natAbs (latticeShift (o + z) ω) k + (o + z) - z
    rw [latticeShift_latticeShift, add_comm z o]
    abel
  · have hall : ∀ o : ℤ × ℤ, ∀ᵐ ω ∂P, latticeShift o ω ∈
        {ω : Config | ∀ (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ))) (Bs : List (ℤ × ℤ × ℕ)),
      (∀ b ∈ Bs, b.1 ≤ b.2.1) → ∀ (pos : Bool) (k : ℕ),
      (∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
        q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
          ∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) →
      ∃ m : ℕ, k ≤ m ∧ ∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
        q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
          (∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
          BlockTest ω q hq (if pos then (k : ℤ) else -(m : ℤ)) (if pos then (m : ℤ) else -(k : ℤ))
            (k : ℝ)} := fun o =>
      (hP.ergodic.1 o).quasiMeasurePreserving.ae hae
    rw [← ae_all_iff] at hall
    filter_upwards [hall] with ω hω o hocc
    have hocc0 : IsOccupied (latticeShift o ω) 0 :=
      ((latticeShift_line_iff ω o).2.2 0).2 (by simpa using hocc)
    obtain ⟨g, hg, hg0, hginj, hgbi⟩ := lineSelectionAux_rootLine hocc0
    obtain ⟨hq', h0', hinj, hbi, hbb⟩ := lineSelectionAux_limit (latticeShift o ω) Q m
      (hQ (latticeShift o ω) (hω o) ⟨g, hg, hg0, hginj, hgbi⟩)
    exact lineSelectionAux_translate (ω := ω) (z := o)
      (q := fun j : ℤ => Q j.natAbs (latticeShift o ω) j) hq' h0' hinj hbi hbb

end AhlbergHoffman.A2.EndBoundary
