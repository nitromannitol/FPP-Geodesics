/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Main.CardRaysCountable
public import AhlbergHoffman.A2.Prescribed.Main.CardRaysUncountable
public import AhlbergHoffman.A2.Prescribed.Main.GapEndIntervalsEmpty
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.CardFinite

/-!
# Proof of `AhlbergHoffman.A2.exists_card_rays_eq`

The statement is the same as that of `AhlbergHoffman/A2/Extension/Surface/CardRaysConstant.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Theorem 1.2, constant ray cardinality** (AH Theorem 2.4 under A2). Under
A2 there is a deterministic cardinal `κ`, a positive multiple of `4`, `ℵ₀` or `2^{ℵ₀}`, such that
almost surely every root has exactly `κ` rays. Moreover `κ = 2^{ℵ₀}` if `D` is uncountable; and if
`D` is countable, then `κ = |D|` when almost surely every complementary end interval `𝒪_J` is
empty, and `κ ∈ {ℵ₀, 2^{ℵ₀}}` otherwise. -/
theorem exists_card_rays_eq (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∃ κ : Cardinal,
      ((∃ m : ℕ, 1 ≤ m ∧ κ = ((4 * m : ℕ) : Cardinal)) ∨ κ = Cardinal.aleph0 ∨
          κ = Cardinal.continuum) ∧
        (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = κ) ∧
        (¬ (slopeSet P).Countable → κ = Cardinal.continuum) ∧
        ((slopeSet P).Countable →
          ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
            (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
              IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) →
            ((∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
                ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) →
              κ = Cardinal.mk (slopeSet P)) ∧
            (¬ (∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
                ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) →
              κ = Cardinal.aleph0 ∨ κ = Cardinal.continuum)) :=
  by
  classical
  obtain ⟨μ, hμ, -, hsym⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hDeq := Prescribed.slopeSet_eq_extremeSlopes P hP μ hμ
  -- canonical families at every slope, and the gap-emptiness event for them
  let F : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ := fun r =>
    if h : r ∈ slopeSet P then Classical.choose h else fun _ x _ => x
  have hF : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (F a) a ∧ IsCanonicalFamily P (F b) b := by
    intro a b hab
    exact ⟨by simpa [F, hab.1] using Classical.choose_spec hab.1,
      by simpa [F, hab.2.1] using Classical.choose_spec hab.2.1⟩
  let κ : Cardinal := if (slopeSet P).Countable then Cardinal.mk (slopeSet P) else Cardinal.continuum
  refine ⟨κ, ?_, ?_, fun h => ite_eq_right h, fun hc G hG => ⟨fun _ => ite_eq_left hc, fun hne => ?_⟩⟩
  · by_cases hc : (slopeSet P).Countable
    · simp only [κ, ite_eq_left hc]
      by_cases hfin : (slopeSet P).Finite
      · left
        rw [hDeq] at hfin ⊢
        exact Prescribed.card_extremeSlopes_of_finite μ hsym hfin
      · right; left
        have hinf : (slopeSet P).Infinite := hfin
        refine le_antisymm (Cardinal.mk_le_aleph0_iff.2 hc.to_subtype) ?_
        exact Cardinal.infinite_iff.1 hinf.to_subtype
    · exact Or.inr (Or.inr (ite_eq_right hc))
  · by_cases hc : (slopeSet P).Countable
    · simp only [κ, ite_eq_left hc]
      exact card_rays_of_countable P hP hc F hF (gap_end_intervals_empty P hP F hF)
    · simp only [κ, ite_eq_right hc]
      exact card_rays_of_not_countable P hP hc
  · exact absurd (gap_end_intervals_empty P hP G hG) hne

end AhlbergHoffman.A2.Prescribed.Main
