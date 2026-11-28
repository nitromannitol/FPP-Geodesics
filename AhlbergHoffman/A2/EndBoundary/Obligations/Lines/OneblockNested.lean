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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockWitness
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockNestedAux

/-!
# Measurable nested choices of `lem:oneblock`
Part IV, Section 2.1 (lem:oneblock, last paragraph: alternately impose the two signs at k = 1, 2, ...; keep the first feasible end index; keep the first extendible letters; the choices are measurable).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **Measurable nested choices of `lem:oneblock`** (Part IV, Section 2.1). Fix a root `o` and a
set `E` of configurations on which every feasible prescription extends by one more block bound (the hypothesis
`hE`, which holds almost surely by `ae_exists_oneblock_extension`). There are measurable lines `Q s` and endpoints
`m s` (stage `s` takes the positive arm for even `s`, the negative arm for odd `s`, and `k = s / 2 + 1`) such that on
`E`, whenever some injective bigeodesic passes through `o`: each `Q s ω` is an injective bigeodesic through `o`, the
lines agree on growing windows, and the block of stage `s` holds for `Q s'` at every later stage `s' ≥ s`. -/
theorem exists_measurable_nestedLines (o : ℤ × ℤ) (E : Set Config)
    (hE : ∀ ω ∈ E, ∀ (S : Finset (ℤ × (ℤ × ℤ))) (Bs : List (ℤ × ℤ × ℕ)), (∀ b ∈ Bs, b.1 ≤ b.2.1) →
      ∀ (pos : Bool) (k : ℕ),
      (∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
        q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
          ∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) →
      ∃ m : ℕ, k ≤ m ∧ ∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
        q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
          (∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
          BlockTest ω q hq (if pos then (k : ℤ) else -(m : ℤ)) (if pos then (m : ℤ) else -(k : ℤ))
            (k : ℝ)) :
    ∃ (Q : ℕ → Config → ℤ → ℤ × ℤ) (m : ℕ → Config → ℕ),
      (∀ s j, Measurable fun ω => Q s ω j) ∧
      ∀ ω ∈ E, (∃ g : ℤ → ℤ × ℤ, ∃ _hg : (∀ j : ℤ, grid.Adj (g j) (g (j + 1))),
          g 0 = o ∧ Function.Injective g ∧ IsBigeodesic ω g) →
        ∀ s : ℕ, s / 2 + 1 ≤ m s ω ∧
          (∃ _hq : (∀ j : ℤ, grid.Adj (Q s ω j) (Q s ω (j + 1))),
            Q s ω 0 = o ∧ Function.Injective (Q s ω) ∧ IsBigeodesic ω (Q s ω)) ∧
          (∀ j : ℤ, |j| ≤ (s : ℤ) + 1 → Q (s + 1) ω j = Q s ω j) ∧
          ∀ s' : ℕ, s ≤ s' → ∃ hq : (∀ j : ℤ, grid.Adj (Q s' ω j) (Q s' ω (j + 1))),
            BlockTest ω (Q s' ω) hq
              (if s % 2 = 0 then ((s / 2 + 1 : ℕ) : ℤ) else -(m s ω : ℤ))
              (if s % 2 = 0 then (m s ω : ℤ) else -((s / 2 + 1 : ℕ) : ℤ)) ((s / 2 + 1 : ℕ) : ℝ) := by
  classical
  choose mm W hmm hWm hspec using fun (s : ℕ) (st : OneblockNestedState) =>
    exists_measurable_oneblockWitness o st.1 st.2 (decide (s % 2 = 0)) (s / 2 + 1)
      (((s / 2 + 1 : ℕ) : ℝ)) (oneblockNestedJ o s st) rfl
  have hstm := oneblockNested_state_measurable W mm hmm hWm
  refine ⟨fun s ω => W s (oneblockNestedState W mm s ω) ω,
    fun s ω => mm s (oneblockNestedState W mm s ω) ω,
    fun s j => oneblockNested_measurable_dep (hstm s) (fun st ω => W s st ω j) (fun st => hWm s st j),
    ?_⟩
  rintro ω hωE ⟨g, hg, hg0, hginj, hgbi⟩
  -- every stage state is feasible and well formed
  have hF : ∀ s : ℕ, oneblockNestedFe o (oneblockNestedState W mm s ω) ω ∧
      ∀ b ∈ (oneblockNestedState W mm s ω).2, b.1 ≤ b.2.1 := by
    intro s
    induction s with
    | zero =>
      rw [oneblockNestedState_zero]
      exact ⟨⟨g, hg, hg0, hginj, hgbi, by simp, by simp⟩, by simp⟩
    | succ s ih =>
      obtain ⟨hfe, hwf⟩ := ih
      have hJ : ω ∈ oneblockNestedJ o s (oneblockNestedState W mm s ω) :=
        hE ω hωE _ _ hwf (decide (s % 2 = 0)) (s / 2 + 1) hfe
      obtain ⟨hk, hq, h0, hinj, hbi, hS, hB, hM⟩ := hspec s _ ω hJ
      rw [oneblockNestedState_succ]
      refine ⟨⟨W s (oneblockNestedState W mm s ω) ω, hq, h0, hinj, hbi, ?_, ?_⟩, ?_⟩
      · intro c hc
        obtain ⟨j, rfl⟩ := oneblockNested_mem_next_fst hc
        rfl
      · intro b hb
        rw [oneblockNestedNext_snd] at hb
        rcases List.mem_append.1 hb with hb | hb
        · exact hB b hb
        · rw [List.mem_singleton.1 hb]
          obtain ⟨e1, e2, e3⟩ := oneblockNestedBlock_eq s (mm s (oneblockNestedState W mm s ω) ω)
          rw [e1, e2, e3]
          exact hM
      · intro b hb
        rw [oneblockNestedNext_snd] at hb
        rcases List.mem_append.1 hb with hb | hb
        · exact hwf b hb
        · rw [List.mem_singleton.1 hb]
          exact oneblockNestedBlock_le hk
  have hS : ∀ s : ℕ, _ := fun s =>
    hspec s _ ω (hE ω hωE _ _ (hF s).2 (decide (s % 2 = 0)) (s / 2 + 1) (hF s).1)
  intro s
  obtain ⟨hk, hq, h0, hinj, hbi, hSs, hB, hM⟩ := hS s
  refine ⟨hk, ⟨hq, h0, hinj, hbi⟩, ?_, ?_⟩
  · intro j hj
    obtain ⟨-, -, -, -, -, hS', -, -⟩ := hS (s + 1)
    have := hS' ((j : ℤ), W s (oneblockNestedState W mm s ω) ω j) (by
      rw [oneblockNestedState_succ]
      exact oneblockNested_window_mem_next_fst ⟨j, oneblockNested_mem_window.2 hj⟩)
    exact this
  · intro s' hs'
    rcases Nat.eq_or_lt_of_le hs' with rfl | hlt
    · refine ⟨hq, ?_⟩
      simpa only [decide_eq_true_eq] using hM
    · obtain ⟨-, hq', -, -, -, -, hB', -⟩ := hS s'
      refine ⟨hq', ?_⟩
      have hmem := oneblockNested_block_mem W mm ω s s' hlt
      have := hB' _ hmem
      obtain ⟨e1, e2, e3⟩ := oneblockNestedBlock_eq s (mm s (oneblockNestedState W mm s ω) ω)
      rw [e1, e2, e3] at this
      simpa only [decide_eq_true_eq] using this

end AhlbergHoffman.A2.EndBoundary
