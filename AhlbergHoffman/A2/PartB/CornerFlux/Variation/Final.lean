/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.FinalPath
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.MeasDeriv
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.MeasPath
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Expectation
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Data
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Nonempty

/-! # A jointly measurable variation-path family

Everything in the plan's `exists_goodVariationPath` except the covariance fields:
jointly measurable path data, the time-derivative measurability of plan amendment 5,
the almost sure `VariationPath` conclusion and the expectation estimate. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The filled path is continuous in time, with the constant extension outside `[a,b]`. -/
theorem continuous_fillCocycle_coordinate {K : Set ℝ} {F : ℝ → Cocycle} {a b : ℝ}
    (hK : IsClosed K) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≤ b) {C : ℝ≥0} (x y : Vertex)
    (hf : LipschitzOnWith C (fun t => F t x y) K) :
    Continuous (fun t => fillCocycle K F a b t x y) := by
  have hl := lipschitzOnWith_fillCocycle_coordinate hK ha hb x y hf
  have hclip : Continuous (fun t : ℝ => max a (min t b)) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hmem (t : ℝ) : max a (min t b) ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have heq (t : ℝ) : fillCocycle K F a b t = fillCocycle K F a b (max a (min t b)) := by
    have h1 : max a (min (max a (min t b)) b) = max a (min t b) := by
      rw [min_eq_left (hmem t).2, max_eq_right (hmem t).1]
    simp only [fillCocycle, h1]
  have : (fun t => fillCocycle K F a b t x y) =
      fun t => fillCocycle K F a b (max a (min t b)) x y := funext fun t => by rw [← heq]
  rw [this]
  exact hl.continuousOn.comp_continuous hclip hmem

end AhlbergHoffman.A2.PartB.CornerFlux
