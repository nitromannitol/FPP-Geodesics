/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Coupling
public import AhlbergHoffman.R418.Basic.Cocycle
public import AhlbergHoffman.Infra.RayGlue

/-!
# Deterministic last-cut comparison

A cocycle dominated by passage times in the original environment remains a lower
bound for walks ending below a cut if passage times from their root to the cut
also dominate the cocycle. Induction from the terminal end implements the last
visit argument without selecting a last visit explicitly.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1

/-- Last-cut comparison, with an arbitrary integer coordinate. -/
theorem last_cut_walk_lower (U W : Config) (f : ℤ × ℤ → ℤ) (r : ℤ)
    (hstep : ∀ u v, grid.Adj u v → f u ≤ f v + 1)
    (heq : ∀ u v (h : grid.Adj u v), f v < r →
      W ⟨s(u, v), h⟩ = U ⟨s(u, v), h⟩)
    (B : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hadd : ∀ a b c, B a c = B a b + B b c)
    (hdom : ∀ a b, B a b ≤ (passageTime U a b : ℝ))
    {a b : ℤ × ℤ} (p : grid.Walk a b)
    (hrow : ∀ z, f z = r → B a z ≤ (passageTime W a z : ℝ))
    (hb : f b ≤ r) : B a b ≤ (walkCost W p : ℝ) := by
  induction p using SimpleGraph.Walk.concatRec with
  | @Hnil u =>
    have hz := hadd u u u
    simp only [walkCost, SimpleGraph.Walk.darts_nil, List.map_nil, List.sum_nil,
      NNReal.coe_zero]
    linarith
  | @Hconcat u v w p h ih =>
    by_cases hw : f w = r
    · exact (hrow w hw).trans (NNReal.coe_le_coe.mpr (Glue.passageTime_le W _))
    · have hw' : f w < r := lt_of_le_of_ne hb hw
      have hv : f v ≤ r := by have := hstep v w h; omega
      have hp := ih hrow hv
      have hedge := (hdom v w).trans
        (NNReal.coe_le_coe.mpr (Glue.passageTime_le U h.toWalk))
      have hc : (walkCost W (p.concat h) : ℝ) =
          (walkCost W p : ℝ) + (walkCost U h.toWalk : ℝ) := by
        rw [SimpleGraph.Walk.concat_eq_append, Glue.walkCost_append, NNReal.coe_add]
        congr 1
        simp [SimpleGraph.Adj.toWalk, walkCost, heq v w h hw']
      rw [hc, hadd u v w]
      exact add_le_add hp hedge

end AhlbergHoffman.Bigeo.Part1
