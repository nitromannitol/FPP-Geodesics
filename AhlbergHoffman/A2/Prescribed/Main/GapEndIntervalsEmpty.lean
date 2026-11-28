/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.GapEmpty

/-!
# Proof of `AhlbergHoffman.A2.gap_end_intervals_empty`

The statement is the same as that of `AhlbergHoffman/A2/Extension/Surface/GapEndIntervalsEmpty.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Theorem 1.2 (i), empty corner end intervals** (Theorem 6.6). Under
A2, for canonical families `G_a, G_b` at the endpoints of every component `J = (a, b)` of `𝒮 \ D`,
almost surely, for every component `J` and every root `x`, no ray from `x` has its end strictly
counterclockwise between those of `G_a(x)` and `G_b(x)`: every end interval `𝒪_J` is empty. -/
theorem gap_end_intervals_empty (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) :
    ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x) :=
  by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hD := Prescribed.slopeSet_eq_extremeSlopes P hP μ hμ
  simp only [hD] at hG ⊢
  exact Prescribed.gap_end_intervals_empty_extreme P hP μ hμ G hG

end AhlbergHoffman.A2.Prescribed.Main
