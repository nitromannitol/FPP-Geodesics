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
public import AhlbergHoffman.Ordinary.Obligations.BothArms.MeasurableWitnessSelectionAuxMain

/-!
# A measurable selection of the witness line

Source: Part I, Section 12 (the least eventual cutoff admitting a witness, then a line in that nonempty compact set, successively taking the first extendible step in a fixed interleaved order on the two arms; the compact prefix tests are Borel; in relative coordinates this choice commutes with translations).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **A measurable selection of the witness line** (Part I, Section 12). For every norm `μ`, set `J` of forms, `n₀`, set
`I` of row indices, level `δ` and `m`, there is a selection `qs ω` of bi-infinite paths, measurable in `ω` coordinate by
coordinate, such that whenever some injective bigeodesic through the origin satisfies (12.1) for `J`, the excess bound `δ`
on the row sites in `I` and the eventual excess bound `m δ`, so does `qs ω`. -/
theorem exists_measurable_witness_selection (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (n₀ : ℕ) (I : Set ℤ) (δ : ℝ)
    (m : ℕ) :
    ∃ qs : Config → ℤ → ℤ × ℤ, (∀ i : ℤ, Measurable fun ω => qs ω i) ∧
      ∀ ω : Config, (∃ q : ℤ → ℤ × ℤ, Function.Injective q ∧ IsBigeodesic ω q ∧ q 0 = (0 : ℤ × ℤ) ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - (0 : ℤ × ℤ))) ∈ J ∧
          fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - (0 : ℤ × ℤ))) ∈ J) ∧
        (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) (q (-(N : ℤ))) (q N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          (m : ℝ) * δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) (q (-(N : ℤ))) (q N))) →
        Function.Injective (qs ω) ∧ IsBigeodesic ω (qs ω) ∧ (qs ω) 0 = (0 : ℤ × ℤ) ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane ((qs ω) j - (0 : ℤ × ℤ))) ∈ J ∧
          fderiv ℝ (⇑μ.1) (-toPlane ((qs ω) (-(j : ℤ)) - (0 : ℤ × ℤ))) ∈ J) ∧
        (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) ((qs ω) (-(N : ℤ))) ((qs ω) N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          (m : ℝ) * δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) ((qs ω) (-(N : ℤ))) ((qs ω) N)) := by
  exact MeasurableWitnessSelectionAux.witness_selection μ J n₀ I δ m

end AhlbergHoffman.Ordinary
