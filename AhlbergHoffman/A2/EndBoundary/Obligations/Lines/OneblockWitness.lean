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
public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockWitnessAux

/-!
# Borel selection of a witness of `J`
Part IV, Section 2.1 (lem:oneblock: "Choose its first feasible m, then the first extendible letters in a fixed interleaved order on the two signs").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **Borel selection of a witness of `J`** (Part IV, Section 2.1). On the event `J` of
`measurableSet_oneblockLevel` there are measurable selections of the endpoint `m` and of a line `q ω` witnessing the
prescription and the block test of level `M` on `q^σ[k, m ω]`. -/
theorem exists_measurable_oneblockWitness (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ))) (Bs : List (ℤ × ℤ × ℕ))
    (pos : Bool) (k : ℕ) (M : ℝ) (J : Set Config)
    (hJ : J = {ω | ∃ m : ℕ, k ≤ m ∧ ∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
      q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
        (∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
        BlockTest ω q hq (if pos then (k : ℤ) else -(m : ℤ)) (if pos then (m : ℤ) else -(k : ℤ)) M}) :
    ∃ (m : Config → ℕ) (q : Config → ℤ → ℤ × ℤ), (∀ r : ℕ, MeasurableSet {ω | m ω = r}) ∧
      (∀ j : ℤ, Measurable fun ω => q ω j) ∧
      ∀ ω ∈ J, k ≤ m ω ∧ ∃ hq : (∀ j : ℤ, grid.Adj (q ω j) (q ω (j + 1))),
        q ω 0 = o ∧ Function.Injective (q ω) ∧ IsBigeodesic ω (q ω) ∧ (∀ c ∈ S, q ω c.1 = c.2) ∧
        (∀ b ∈ Bs, BlockTest ω (q ω) hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
        BlockTest ω (q ω) hq (if pos then (k : ℤ) else -(m ω : ℤ)) (if pos then (m ω : ℤ) else -(k : ℤ)) M := by
  classical
  -- the block tests of level `M` at the endpoint `m`
  set Tm : ℕ → List (ℤ × ℤ × ℝ) := fun m => (Bs.map fun b => (b.1, b.2.1, (b.2.2 : ℝ))) ++
    [((if pos then (k : ℤ) else -(m : ℤ)), (if pos then (m : ℤ) else -(k : ℤ)), M)] with hTm
  have hcl : ∀ m, AhlbergHoffman.Bigeo.IsFClosed (oneblockWitFam o S (Tm m)) := fun m =>
    oneblockWit_isFClosed_fam o S (Tm m)
  choose ξ hξm hξ using fun m => oneblockWit_exists_measurable_sel (hcl m)
  -- the first feasible endpoint
  set Q : Config → ℕ → Prop := fun ω m => k ≤ m ∧ (oneblockWitFam o S (Tm m) ω).Nonempty with hQdef
  have hQ : ∀ m, MeasurableSet {ω | Q ω m} := fun m =>
    (MeasurableSet.const (k ≤ m)).inter (oneblockWit_measurableSet_nonempty o S (Tm m))
  set msel : Config → ℕ := fun ω => sInf {m | Q ω m} with hmseldef
  have hmsel : Measurable msel := oneblockWit_measurable_sInf Q hQ
  -- the lexicographic selection of the code at that endpoint
  set ξsel : Config → ℕ → Fin 4 × Fin 4 := fun ω => ξ (msel ω) ω with hξseldef
  have hξsel : ∀ n, Measurable fun ω => ξsel ω n := fun n =>
    oneblockWit_measurable_glue msel hmsel (fun m ω => ξ m ω n) fun m => hξm m n
  refine ⟨msel, fun ω j => AhlbergHoffman.Bigeo.Part2.decode o (ξsel ω) j,
    fun r => hmsel (measurableSet_singleton r),
    fun j => oneblockWit_measurable_decode o ξsel hξsel j, ?_⟩
  intro ω hω
  rw [hJ] at hω
  obtain ⟨m₀, hkm₀, q, hq, h0, hinj, hg, hS, hB, hM⟩ := hω
  have hne : Q ω m₀ := by
    refine ⟨hkm₀, oneblockWit_mem_of_spec hq h0 hinj hg hS fun t ht => ?_⟩
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
      exact hB b hb
    · rw [List.mem_singleton.1 ht]
      exact hM
  have hmem : msel ω ∈ {m | Q ω m} := Nat.sInf_mem ⟨m₀, hne⟩
  obtain ⟨hkm, hnonempty⟩ := hmem
  have hfam : ξsel ω ∈ oneblockWitFam o S (Tm (msel ω)) ω := hξ (msel ω) ω hnonempty
  obtain ⟨h0', hinj', hg', hS', hT'⟩ := oneblockWit_spec_of_mem hfam
  refine ⟨hkm, AhlbergHoffman.Bigeo.Part2.adj_decode o (ξsel ω), h0', hinj', hg', hS',
    fun b hb => ?_, ?_⟩
  · exact hT' _ (List.mem_append_left _ (List.mem_map_of_mem hb))
  · exact hT' _ (List.mem_append_right _ (List.mem_singleton_self _))

end AhlbergHoffman.A2.EndBoundary
