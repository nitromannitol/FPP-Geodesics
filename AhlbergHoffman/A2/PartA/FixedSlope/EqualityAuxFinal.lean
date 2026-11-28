/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.EqualityAuxDrift
public import AhlbergHoffman.A2.PartA.FixedSlope.EqualityAuxShift

/-!
# Fixed-slope uniqueness: from adjacent increments to all boundary pairs

A candidate with a nonzero adjacent increment yields a witness in a shifted environment, and
equal adjacent increments of two restricted cocycles give equal increments for all pairs.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem fixed_translate_witness (n a : Z2) (p : ℤ → fixedHalfPlane n a)
    (hp : fixedBoundaryParam n a p) (r : Plane →L[ℝ] ℝ)
    (B : Config → fixedHalfPlane n a → fixedHalfPlane n a → ℝ) (ω : Config)
    (hCov : ∀ l x y : ℤ, B (latticeShift (l • fixedTau n) ω) (p x) (p y) =
      B ω (p (x + l)) (p (y + l)))
    (g : ℕ → fixedHalfPlane n a) (Bg : fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (hray : IsRay ω (fixedUnderlying g)) (hlin : BusemannLinearTo ω (fixedUnderlying g) r)
    (hlim : fixedRestrictedLimits ω (fixedHalfPlane n a) g Bg) (k : ℤ) (σ q : ℝ)
    (hq : q < σ * (Bg (p k) (p (k + 1)) - B ω (p k) (p (k + 1)))) :
    ∃ y, (latticeShift (k • fixedTau n) ω, y) ∈ fixedWitnessRelation n a p r B σ q := by
  obtain ⟨g', B', hray', hlin', hlim', hidx⟩ := fixed_cand_shift n a p hp r (-k)
    (latticeShift (k • fixedTau n) ω) g Bg
    (by rw [fixed_latticeShift_cancel]; exact hray)
    (by rw [fixed_latticeShift_cancel]; exact hlin)
    (by rw [fixed_latticeShift_cancel]; exact hlim)
  obtain ⟨b', hb', hl'⟩ := hlin'
  refine ⟨(g', b', B'), hray', hb', hl', hlim', ?_⟩
  have h1 : B' (p 0) (p 1) = Bg (p k) (p (k + 1)) := by
    rw [hidx 0 1, show (0 : ℤ) - -k = k by ring, show (1 : ℤ) - -k = k + 1 by ring]
  have h2 : B (latticeShift (k • fixedTau n) ω) (p 0) (p 1) = B ω (p k) (p (k + 1)) := by
    rw [hCov k 0 1, show (0 : ℤ) + k = k by ring, show (1 : ℤ) + k = k + 1 by ring]
  show q < σ * (B' (p 0) (p 1) - B (latticeShift (k • fixedTau n) ω) (p 0) (p 1))
  rw [h1, h2]
  exact hq

theorem fixed_eq_of_adjacent {ω₁ ω₂ : Config} {H : Set Z2} {g₁ g₂ : ℕ → H} {B₁ B₂ : H → H → ℝ}
    (h₁ : fixedRestrictedLimits ω₁ H g₁ B₁) (h₂ : fixedRestrictedLimits ω₂ H g₂ B₂)
    (p : ℤ → H) (hadj : ∀ k, B₁ (p k) (p (k + 1)) = B₂ (p k) (p (k + 1))) :
    ∀ i j, B₁ (p i) (p j) = B₂ (p i) (p j) := by
  have hfwd : ∀ i j : ℤ, i ≤ j → B₁ (p i) (p j) = B₂ (p i) (p j) := by
    intro i j hij
    induction j, hij using Int.leInduction with
    | base => rw [fixedRestrictedLimits_self h₁, fixedRestrictedLimits_self h₂]
    | succ j hij ih =>
      rw [fixedRestrictedLimits_cocycle h₁ (p i) (p j) (p (j + 1)),
        fixedRestrictedLimits_cocycle h₂ (p i) (p j) (p (j + 1)), ih, hadj j]
  have hanti : ∀ (ω : Config) (g : ℕ → H) (B : H → H → ℝ), fixedRestrictedLimits ω H g B →
      ∀ x y, B x y = - B y x := by
    intro ω g B hB x y
    have := fixedRestrictedLimits_cocycle hB x y x
    rw [fixedRestrictedLimits_self hB] at this
    linarith
  intro i j
  rcases le_total i j with h | h
  · exact hfwd i j h
  · rw [hanti ω₁ g₁ B₁ h₁, hanti ω₂ g₂ B₂ h₂, hfwd j i h]

end AhlbergHoffman.A2.PartA
