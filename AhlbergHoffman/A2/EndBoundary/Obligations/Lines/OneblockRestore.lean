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
public import AhlbergHoffman.A2.PartB.TransferAux.Edge
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockRestoreAux

/-!
# Restore step: the output witness uses the edited edge and shares the input prefix through it
Part IV, Section 2.1 (lem:oneblock: every line witnessing J_{h+1} in the output must use e; the two minimizing prefixes to the far endpoint coincide by uniqueness).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **Restore step: the output witness uses the edited edge and shares the input prefix through it**
(Part IV, Section 2.1). Let `ω ∉ J'` (the level event of a prescription, level
`M'`), lower the weight of `e` to `r ≤ ω e` with a metric lowered configuration `ω'`, let `q` be a bigeodesic of
`ω'` through the root using `e` on its arm `pos` at index `l`, and let `q'` witness `J'` at `ω'`. Then `q'` uses `e`
on one of its arms and the first `l + 1` steps of that arm are the first `l + 1` steps of the arm of `q`. -/
theorem oneblock_witness_uses_lowered_edge (ω : Config) (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ)))
    (Bs : List (ℤ × ℤ × ℕ)) (pos : Bool) (k : ℕ) (M' : ℝ) (J' : Set Config)
    (hJ' : J' = {ω | ∃ m : ℕ, k ≤ m ∧ ∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
      q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
        (∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
        BlockTest ω q hq (if pos then (k : ℤ) else -(m : ℤ)) (if pos then (m : ℤ) else -(k : ℤ)) M'})
    (hnot : ω ∉ J') (e : Edge) (r : ℝ≥0) (hr : r ≤ ω e) (hω' : IsMetricConfig (Function.update ω e r))
    (q : ℤ → ℤ × ℤ) (hq0 : q 0 = o) (hbi : IsBigeodesic (Function.update ω e r) q) (l : ℕ)
    (hel : (e : Sym2 (ℤ × ℤ)) =
      if pos then s(q (l : ℤ), q ((l : ℤ) + 1)) else s(q (-(l : ℤ)), q (-(l : ℤ) - 1)))
    (m' : ℕ) (hm' : k ≤ m') (q' : ℤ → ℤ × ℤ) (hq' : ∀ j : ℤ, grid.Adj (q' j) (q' (j + 1)))
    (hq'0 : q' 0 = o) (hinj' : Function.Injective q') (hbi' : IsBigeodesic (Function.update ω e r) q')
    (hS' : ∀ c ∈ S, q' c.1 = c.2)
    (hBs' : ∀ b ∈ Bs, BlockTest (Function.update ω e r) q' hq' b.1 b.2.1 (b.2.2 : ℝ))
    (hM' : BlockTest (Function.update ω e r) q' hq' (if pos then (k : ℤ) else -(m' : ℤ))
      (if pos then (m' : ℤ) else -(k : ℤ)) M') :
    ∃ pos' : Bool, ∀ j : ℕ, j ≤ l + 1 →
      (if pos' then q' (j : ℤ) else q' (-(j : ℤ))) = (if pos then q (j : ℤ) else q (-(j : ℤ))) := by
  -- Step 1: the output line `q'` uses `e`; otherwise it witnesses `J'` at `ω`.
  by_cases huse : ∃ j : ℤ, s(q' j, q' (j + 1)) = (e : Sym2 (ℤ × ℤ))
  swap
  · exfalso
    push Not at huse
    apply hnot
    rw [hJ']
    exact ⟨m', hm', q', hq', hq'0, hinj', oneblockRestore_isBigeodesic_of_avoids hr hbi' huse, hS',
      fun b hb => oneblockRestore_blockTest_of_avoids hr hq' huse (hBs' b hb),
      oneblockRestore_blockTest_of_avoids hr hq' huse hM'⟩
  -- Step 2: both lines traverse `e` as a step of an arm; the two arms are rays from `o` in `ω'`,
  -- which has unique finite geodesics, so the prefixes through `e` agree.
  obtain ⟨j, hj⟩ := huse
  obtain ⟨pos', i', hi'⟩ := oneblockRestore_exists_arm_index q' j
  refine ⟨pos', ?_⟩
  have hg : (fun k : ℕ => if pos then q (k : ℤ) else q (-(k : ℤ))) ∈
      rays (Function.update ω e r) o := by
    have := oneblockRestore_arm_mem_rays hbi pos
    rwa [hq0] at this
  have hg' : (fun k : ℕ => if pos' then q' (k : ℤ) else q' (-(k : ℤ))) ∈
      rays (Function.update ω e r) o := by
    have := oneblockRestore_arm_mem_rays hbi' pos'
    rwa [hq'0] at this
  exact oneblockRestore_prefix_eq hω'.2.2 hg hg' (i := l) (i' := i')
    (hi'.trans (hj.trans (oneblockRestore_arm_edge_eq q pos l hel).symm))

end AhlbergHoffman.A2.EndBoundary
