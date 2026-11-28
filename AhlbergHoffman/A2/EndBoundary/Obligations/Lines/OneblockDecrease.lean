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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockDecreaseAuxBlock

/-!
# The decrease step of `lem:oneblock`
Part IV, Section 2.1 (lem:oneblock, second paragraph: the decrease step at a heavy edge).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **The decrease step of `lem:oneblock`** (Part IV, Section 2.1). Let `q` be an injective
bigeodesic of `ω` with old block bounds `Bs` and a block bound `M` on `q^σ[k, m]`. Lower the weight of the edge
`e = {q_l, q_{l+1}}` (positive arm; the edge `{q_{-l}, q_{-l-1}}` for `pos = false`), `l ≥ k`, from `ω e` to `r ≤ ω e`.
Then `q` is still a bigeodesic, the old bounds persist, and the block bound on the interval enlarged through `e`
improves by the saving `ω e - r`. -/
theorem oneblock_update_of_lowered_edge (ω : Config) (q : ℤ → ℤ × ℤ)
    (hq : ∀ j : ℤ, grid.Adj (q j) (q (j + 1))) (hinj : Function.Injective q) (hbi : IsBigeodesic ω q)
    (Bs : List (ℤ × ℤ × ℕ)) (hBsab : ∀ b ∈ Bs, b.1 ≤ b.2.1)
    (hBs : ∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ))
    (pos : Bool) (k m : ℕ) (M : ℝ)
    (hM : BlockTest ω q hq (if pos then (k : ℤ) else -(m : ℤ)) (if pos then (m : ℤ) else -(k : ℤ)) M)
    (e : Edge) (r : ℝ≥0) (hr : r ≤ ω e) (l : ℕ) (hkl : k ≤ l)
    (hel : (e : Sym2 (ℤ × ℤ)) =
      if pos then s(q (l : ℤ), q ((l : ℤ) + 1)) else s(q (-(l : ℤ)), q (-(l : ℤ) - 1))) :
    IsBigeodesic (Function.update ω e r) q ∧
      (∀ b ∈ Bs, BlockTest (Function.update ω e r) q hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
      BlockTest (Function.update ω e r) q hq
        (if pos then (k : ℤ) else -((max m (l + 1) : ℕ) : ℤ))
        (if pos then ((max m (l + 1) : ℕ) : ℤ) else -(k : ℤ)) (M + ((ω e : ℝ) - (r : ℝ))) := by
  have hbase : ∀ c : ℤ, (e : Sym2 (ℤ × ℤ)) = s(q c, q (c + 1)) →
      IsBigeodesic (Function.update ω e r) q ∧
        ∀ b ∈ Bs, BlockTest (Function.update ω e r) q hq b.1 b.2.1 (b.2.2 : ℝ) := fun c hec =>
    ⟨oneblockDec_bigeodesic_update hbi hinj hr hec.symm, fun b hb =>
      oneblockDec_blockTest_persist ω q hq hinj hbi e r hr c hec _ _ (hBsab b hb) _ (hBs b hb)⟩
  cases pos
  · have hec : (e : Sym2 (ℤ × ℤ)) = s(q (-(l : ℤ) - 1), q (-(l : ℤ) - 1 + 1)) := by
      simp only [Bool.false_eq_true, ite_false] at hel
      rw [hel, Sym2.eq_swap, show -(l : ℤ) - 1 + 1 = -(l : ℤ) by ring]
    refine ⟨(hbase _ hec).1, (hbase _ hec).2, ?_⟩
    simp only [Bool.false_eq_true, ite_false] at hM ⊢
    exact oneblockDec_blockTest_new ω q hq hinj e r _ hec _ _ _ _ (by omega) (by omega)
      (by omega) (by omega) M hM
  · have hec : (e : Sym2 (ℤ × ℤ)) = s(q (l : ℤ), q ((l : ℤ) + 1)) := by
      simpa only [ite_true] using hel
    refine ⟨(hbase _ hec).1, (hbase _ hec).2, ?_⟩
    simp only [ite_true] at hM ⊢
    exact oneblockDec_blockTest_new ω q hq hinj e r _ hec _ _ _ _ (by omega) (by omega)
      (by omega) (by omega) M hM

end AhlbergHoffman.A2.EndBoundary
