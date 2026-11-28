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
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairOneSidedBound
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairWallExcessAuxWalk

/-!
# The wall estimate (W)

Source: Part I, Section 7 ((W): T(p,0) ≥ T(p,h) - T(0,h) ≥ λ T(p,0) - C_λ for wall vertices p < 0 ≤ h).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The wall estimate (W)** (Part I, Section 7). Under the broader law, for the staircase of `q = (a, b)`, almost
surely for every `λ < 1` there is a finite `C` with
`T(p, 0) ≥ T(p, h) - T(0, h) ≥ λ T(p, 0) - C` for all wall vertices `p = w_s`, `h = w_t`, `s < 0 ≤ t`. -/
theorem ae_stair_wall_excess_le (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (a : ℕ+) (b : ℕ) (hb : b ≤ a) :
    ∀ᵐ ω ∂P, ∀ lam : ℝ, lam < 1 → ∃ C : ℝ, ∀ s t : ℤ, s < 0 → 0 ≤ t →
      (passageTime ω (stairVertex a b s) (stairVertex a b t) : ℝ) -
          passageTime ω (stairVertex a b 0) (stairVertex a b t) ≤
        passageTime ω (stairVertex a b s) (stairVertex a b 0) ∧
      lam * passageTime ω (stairVertex a b s) (stairVertex a b 0) - C ≤
        (passageTime ω (stairVertex a b s) (stairVertex a b t) : ℝ) -
          passageTime ω (stairVertex a b 0) (stairVertex a b t) := by
  filter_upwards [ae_ofReal_le_passageTimeIn_stair P hP μ hμ a b hb (H := stairUpper a b) (Or.inl rfl),
    ae_ofReal_le_passageTimeIn_stair P hP μ hμ a b hb (H := stairLower a b) (Or.inr rfl)] with ω hU hL
  exact StairWallExcessAux.wall_estimate ω a b hU hL

end AhlbergHoffman.Ordinary
