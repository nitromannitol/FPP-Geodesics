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
public import AhlbergHoffman.Ordinary.Core.Staircase
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairExcessSublinear
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairOneSidedBoundAuxCombine

/-!
# The one-sided bound

Source: Part I, Section 7 (D(a,h) ≥ T(0,h) + λ T(a,0) - C_λ for a < 0 ≤ h).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The one-sided bound** (Part I, Section 7). Under the broader law, for each closed side `H` of the staircase of
`q = (a, b)`, almost surely for every `λ < 1` there is a finite `C` with
`D(w_s, w_t) ≥ T(0, w_t) + λ T(w_s, 0) - C` for all indices `s < 0 ≤ t`. -/
theorem ae_ofReal_le_passageTimeIn_stair (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (a : ℕ+) (b : ℕ) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) :
    ∀ᵐ ω ∂P, ∀ lam : ℝ, lam < 1 → ∃ C : ℝ, ∀ s t : ℤ, s < 0 → 0 ≤ t →
      ENNReal.ofReal ((passageTime ω (stairVertex a b 0) (stairVertex a b t) : ℝ) +
          lam * passageTime ω (stairVertex a b s) (stairVertex a b 0) - C) ≤
        passageTimeIn ω H (stairVertex a b s) (stairVertex a b t) := by
  filter_upwards [ae_passageTimeIn_stair_excess_le P hP a b hb hH, hμ] with ω hex hshape
  exact fun lam hlam => StairOneSidedBoundAux.exists_const a b μ ω hb hH hex hshape hlam

end AhlbergHoffman.Ordinary
