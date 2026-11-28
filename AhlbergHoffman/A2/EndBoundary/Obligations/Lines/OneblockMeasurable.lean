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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockMeasurableAux

/-!
# The feasibility events of `lem:oneblock` are Borel
Part IV, Section 2.1 (lem:oneblock, first paragraph: the feasibility events J_h are Borel).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **The feasibility events of `lem:oneblock` are Borel** (Part IV, Section 2.1). Fix a
root `o`, a finite set `S` of prescribed vertices `q i = x` (the finite central word) and a finite list `Bs` of old
avoidance bounds `(a, b, M)` (integer `M`). The event `Fe` that some injective bigeodesic `q` through `o` satisfies the
prescription, and the event `J` that moreover, for a sign (`pos = true` for the positive arm) and `k`, some interval
`q^σ[k, m]`, `m ≥ k`, passes the block test `eq:blocktest` with the bound `M`, are Borel. -/
theorem measurableSet_oneblockLevel (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ))) (Bs : List (ℤ × ℤ × ℕ))
    (pos : Bool) (k : ℕ) (M : ℝ) (Fe J : Set Config)
    (hFe : Fe = {ω | ∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
      q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
        ∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)})
    (hJ : J = {ω | ∃ m : ℕ, k ≤ m ∧ ∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
      q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
        (∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
        BlockTest ω q hq (if pos then (k : ℤ) else -(m : ℤ)) (if pos then (m : ℤ) else -(k : ℤ)) M}) :
    MeasurableSet Fe ∧ MeasurableSet J := by
  subst hFe hJ
  refine ⟨?_, ?_⟩
  · convert oneblockMeas_measurableSet_feasible o S
      (Bs.map fun b => (b.1, b.2.1, (b.2.2 : ℝ))) using 1
    ext ω
    constructor
    · rintro ⟨q, hq, h0, hinj, hg, hS, hB⟩
      refine ⟨q, hq, h0, hinj, hg, hS, fun t ht => ?_⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
      exact hB b hb
    · rintro ⟨q, hq, h0, hinj, hg, hS, hB⟩
      exact ⟨q, hq, h0, hinj, hg, hS, fun b hb => hB _ (List.mem_map_of_mem hb)⟩
  · have hU : {ω : Config | ∃ m : ℕ, k ≤ m ∧ ∃ q : ℤ → ℤ × ℤ,
        ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
        q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
          (∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
          BlockTest ω q hq (if pos then (k : ℤ) else -(m : ℤ))
            (if pos then (m : ℤ) else -(k : ℤ)) M} =
        ⋃ m : ℕ, {ω : Config | k ≤ m} ∩ {ω : Config | ∃ q : ℤ → ℤ × ℤ,
          ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
          q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
            ∀ t ∈ (Bs.map fun b => (b.1, b.2.1, (b.2.2 : ℝ))) ++
              [((if pos then (k : ℤ) else -(m : ℤ)),
                (if pos then (m : ℤ) else -(k : ℤ)), M)],
              BlockTest ω q hq t.1 t.2.1 t.2.2} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨m, hkm, q, hq, h0, hinj, hg, hS, hB, hM⟩
        refine ⟨m, hkm, q, hq, h0, hinj, hg, hS, fun t ht => ?_⟩
        rcases List.mem_append.1 ht with ht | ht
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
          exact hB b hb
        · rw [List.mem_singleton.1 ht]
          exact hM
      · rintro ⟨m, hkm, q, hq, h0, hinj, hg, hS, hT⟩
        exact ⟨m, hkm, q, hq, h0, hinj, hg, hS,
          fun b hb => hT _ (List.mem_append_left _ (List.mem_map_of_mem hb)),
          hT _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
    rw [hU]
    exact MeasurableSet.iUnion fun m =>
      (MeasurableSet.const _).inter (oneblockMeas_measurableSet_feasible o S _)

end AhlbergHoffman.A2.EndBoundary
