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
public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux
public import AhlbergHoffman.Bigeo.Core.Konig
public import AhlbergHoffman.Ordinary.Obligations.BothArms.ClosedWordTestsForLinesAuxGeometry

/-!
# Closed word tests for lines through a site

Source: Part I, Section 12 (compact product of the four-letter step spaces of the two arms; simplicity, the directions tested in (12.1) and a specified prefix are closed word tests; strictly cheaper competing walks detect failure of minimality; failure of a lower bound is detected by one symmetric segment and two finite walks; closed also with avoidance of a specified edge).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Closed word tests for lines through a site** (Part I, Section 12). The family of coded bi-infinite paths
through `o` that are injective bigeodesics with (12.1) (the gradients of `μ` at the outgoing vertices of both arms
lie in `J` from index `n₀`), the excess bound `δ` at the row sites `o + (i, 0)`, `i ∈ I`, the excess bound `c` at all
row sites from `i₁`, and the avoidance of a set `Λ` of bonds among the first `nΛ` steps of each arm, is a closed family
of words over the alphabet `Fin 4 × Fin 4`: its sets are given by measurable tests on every finite prefix. -/
theorem isFClosed_setOf_isWitness (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (o : ℤ × ℤ) (n₀ : ℕ) (I : Set ℤ)
    (δ c : ℝ) (i₁ : ℤ) (Λ : Set Edge) (nΛ : ℕ) :
    Bigeo.IsFClosed (fun ω : Config => {ξ : ℕ → Fin 4 × Fin 4 |
      Function.Injective (Bigeo.Part2.decode o ξ) ∧ IsBigeodesic ω (Bigeo.Part2.decode o ξ) ∧
      (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane ((Bigeo.Part2.decode o ξ) j - o)) ∈ J ∧
        fderiv ℝ (⇑μ.1) (-toPlane ((Bigeo.Part2.decode o ξ) (-(j : ℤ)) - o)) ∈ J) ∧
      (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω (o + (i, 0)) ((Bigeo.Part2.decode o ξ) (-(N : ℤ))) ((Bigeo.Part2.decode o ξ) N)) ∧
      (∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
        c ≤ passExcess ω (o + (i, 0)) ((Bigeo.Part2.decode o ξ) (-(N : ℤ))) ((Bigeo.Part2.decode o ξ) N)) ∧
      (∀ e ∈ Λ, ∀ m : ℕ, m < nΛ →
        (e : Sym2 (ℤ × ℤ)) ≠ s((Bigeo.Part2.decode o ξ) (m : ℤ), (Bigeo.Part2.decode o ξ) ((m : ℤ) + 1)) ∧
          (e : Sym2 (ℤ × ℤ)) ≠ s((Bigeo.Part2.decode o ξ) (-(m : ℤ)), (Bigeo.Part2.decode o ξ) (-(m : ℤ) - 1)))}) := by
  exact ClosedWordTestsForLinesAux.isFClosed_aux μ J o n₀ I δ c i₁ Λ nΛ

end AhlbergHoffman.Ordinary
