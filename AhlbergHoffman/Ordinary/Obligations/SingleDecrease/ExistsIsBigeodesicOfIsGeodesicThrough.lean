/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsIsBigeodesicOfIsGeodesicThroughAuxGeometry

/-!
# Limits of geodesics through a fixed site are bigeodesics

Source: Part I, Section 9 (geodesics through the same vertex w with both lengths diverging: diagonal stabilization gives a two-sided minimizing path through w).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Limits of geodesics through a fixed site are bigeodesics** (Part I, Section 9). Let `p j` be geodesic walks from
`b j` to `z j`, with `b j` and `z j` tending to infinity, all visiting a fixed site `w`. Then there is a bigeodesic `q`
through `w` (`q 0 = w`) such that for every `m` and infinitely many `j`, the first `m` steps of `p j` after its first
visit to `w` agree with `q 0, …, q m`, and the first `m` steps before that visit, read backwards, agree with
`q 0, q (-1), …, q (-m)`. -/
theorem exists_isBigeodesic_of_isGeodesic_through (ω : Config) (w : ℤ × ℤ) (b z : ℕ → ℤ × ℤ)
    (hb : Tendsto b atTop cofinite) (hz : Tendsto z atTop cofinite)
    (p : ∀ j, grid.Walk (b j) (z j)) (hp : ∀ j, IsGeodesic ω (p j)) (hw : ∀ j, w ∈ (p j).support) :
    ∃ q : ℤ → ℤ × ℤ, IsBigeodesic ω q ∧ q 0 = w ∧ ∀ m : ℕ, ∃ᶠ j in atTop, ∀ i : ℕ, i ≤ m →
      ((p j).dropUntil w (hw j)).getVert i = q i ∧
        ((p j).takeUntil w (hw j)).reverse.getVert i = q (-(i : ℤ)) := by
  obtain ⟨q, hq⟩ := ExistsIsBigeodesicOfIsGeodesicThroughAux.exists_limit_word w p hw
  refine ⟨q, ExistsIsBigeodesicOfIsGeodesicThroughAux.isBigeodesic_of_windows p w hw q hp hb hz hq,
    ?_, fun m => (hq m).mono fun j hj i hi => ?_⟩
  · obtain ⟨j, hj⟩ := (hq 0).exists
    rw [← hj 0 (by simp), ← Nat.cast_zero (R := ℤ),
      ExistsIsBigeodesicOfIsGeodesicThroughAux.word_natCast]
    exact SimpleGraph.Walk.getVert_zero _
  · have hi' : |(i : ℤ)| ≤ m := by rw [abs_of_nonneg (Int.natCast_nonneg i)]; exact_mod_cast hi
    refine ⟨?_, ?_⟩
    · rw [← ExistsIsBigeodesicOfIsGeodesicThroughAux.word_natCast _ w (hw j), hj i hi']
    · rw [← ExistsIsBigeodesicOfIsGeodesicThroughAux.word_neg_natCast _ w (hw j),
        hj (-(i : ℤ)) (by rwa [abs_neg])]

end AhlbergHoffman.Ordinary
