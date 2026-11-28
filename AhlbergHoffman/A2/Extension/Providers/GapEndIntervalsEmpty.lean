/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartA
public import AhlbergHoffman.A2.PartE.Obligations.GapEmptiness

/-!
# Proof of `AhlbergHoffman.A2.gap_end_intervals_empty`

For each component `J = (a, b)` of `𝒮 \ D`, `PartE.gap_end_interval_empty` gives `P(𝒪_J = ∅) = 1`
for the given canonical families at its endpoints. There are countably many components
(`PartA.countable_isGap`), so one almost sure event serves all of them.
-/

public section

open MeasureTheory

namespace AhlbergHoffman.A2.Extension.Providers.GapEndIntervalsEmpty

/-- **Empty corner end intervals.** Under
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
  -- each component `J = (a, b)` has an empty end interval; one event serves the countably many components
  have hgap : ∀ ab ∈ {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) | IsGap (slopeSet P) ab.1 ab.2},
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G ab.1 ω x) g (G ab.2 ω x) := by
    rintro ⟨a, b⟩ hab
    exact PartE.gap_end_interval_empty P hP hab (hG a b hab).1 (hG a b hab).2
  have hall := (MeasureTheory.ae_ball_iff (PartA.countable_isGap P hP)).2 hgap
  filter_upwards [hall] with ω hω a b hab
  exact hω (a, b) hab

end AhlbergHoffman.A2.Extension.Providers.GapEndIntervalsEmpty
