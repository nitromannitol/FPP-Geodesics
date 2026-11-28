/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.GapEmpty
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.Realization

/-!
# Proof of `AhlbergHoffman.A2.realized_slopes_eq_slopeSet`

The statement is the same as that of `AhlbergHoffman/A2/Extension/Surface/RealizedSlopesEqSlopeSet.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Theorem 1.1 (i), `C = D`**. Under A2, almost surely, at every root `x`, the
slopes of the Busemann-linear rays from `x` form exactly the slope set `D`; and for the canonical
families `G_a, G_b` at the endpoints of the components `J = (a, b)` of `𝒮 \ D`, almost surely no
ray at any root whose end lies strictly between those of `G_a` and `G_b` (a ray of `𝒪_J`) is
Busemann-linear. -/
theorem realized_slopes_eq_slopeSet (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} = slopeSet P) ∧
      ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
        (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
          IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) →
        ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
          ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
            ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r :=
  by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hD := Prescribed.slopeSet_eq_extremeSlopes P hP μ hμ
  refine ⟨?_, fun G hG => ?_⟩
  · rw [hD]
    exact Prescribed.ae_realized_eq_extremeSlopes P hP μ hμ
  · simp only [hD] at hG ⊢
    filter_upwards [Prescribed.gap_end_intervals_empty_extreme P hP μ hμ G hG] with ω hω a b hab x g hg
      hccw
    exact absurd hccw (hω a b hab x g hg)

end AhlbergHoffman.A2.Prescribed.Main
