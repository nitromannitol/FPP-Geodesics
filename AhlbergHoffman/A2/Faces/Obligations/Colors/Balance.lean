/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Colors.BalanceAux

/-!
# Balance of arrivals and departures on a closed walk
Part II, Section 5.1 (balance on a closed walk).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Balance of arrivals and departures on a closed walk** (Part II, Section 5.1 and (5.2)). Along a
closed list of vertices with colours in `Fin 3`, the three signed transition counts `N_{01}, N_{12}, N_{20}`
coincide. In particular, if some colour does not occur, then `N_{01} = 0`. -/
theorem signedTransitions_balance (col : ℤ × ℤ → Fin 3) (W : List (ℤ × ℤ)) :
    (signedTransitions col 0 1 W = signedTransitions col 1 2 W ∧
        signedTransitions col 1 2 W = signedTransitions col 2 0 W) ∧
      ∀ k : Fin 3, (∀ w ∈ W, col w ≠ k) → signedTransitions col 0 1 W = 0 := by
  have h01 : signedTransitions col 0 1 W = signedTransitions col 1 2 W :=
    balance_signedTransitions_sub col 0 1 2 W 1 balanceStep_zero_one_sub_one_two
  have h12 : signedTransitions col 1 2 W = signedTransitions col 2 0 W :=
    balance_signedTransitions_sub col 1 2 0 W 2 balanceStep_one_two_sub_two_zero
  refine ⟨⟨h01, h12⟩, fun k hk => ?_⟩
  fin_cases k
  · exact balance_signedTransitions_eq_zero_of_absent col 0 1 0 (Or.inl rfl) W hk
  · exact balance_signedTransitions_eq_zero_of_absent col 0 1 1 (Or.inr rfl) W hk
  · rw [h01]
    exact balance_signedTransitions_eq_zero_of_absent col 1 2 2 (Or.inr rfl) W hk

end AhlbergHoffman.A2.Faces
