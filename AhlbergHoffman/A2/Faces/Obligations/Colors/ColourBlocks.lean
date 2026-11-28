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
# Colour blocks on a face
Part II, Section 5.1 (eq:face-index: a colour repeated at opposite corners is impossible, the three colour blocks occur in the order a, b, d).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Colour blocks on a face** (Part II, Section 5.1). Let `w₀, w₁, w₂, w₃` be the vertices of a
face in counterclockwise order, coloured by `col`. Suppose that whenever three of them carry three distinct
colours, these colours (read in the counterclockwise order of the three vertices) are a cyclic rotation of
`0, 1, 2`. Then `N_{01}` along the boundary is `1` if all three colours occur and `0` otherwise. -/
theorem signedTransitions_of_cyclic_colour_order (col : ℤ × ℤ → Fin 3) (w₀ w₁ w₂ w₃ : ℤ × ℤ)
    (h012 : col w₀ ≠ col w₁ → col w₁ ≠ col w₂ → col w₀ ≠ col w₂ →
      col w₁ = col w₀ + 1 ∧ col w₂ = col w₁ + 1)
    (h013 : col w₀ ≠ col w₁ → col w₁ ≠ col w₃ → col w₀ ≠ col w₃ →
      col w₁ = col w₀ + 1 ∧ col w₃ = col w₁ + 1)
    (h023 : col w₀ ≠ col w₂ → col w₂ ≠ col w₃ → col w₀ ≠ col w₃ →
      col w₂ = col w₀ + 1 ∧ col w₃ = col w₂ + 1)
    (h123 : col w₁ ≠ col w₂ → col w₂ ≠ col w₃ → col w₁ ≠ col w₃ →
      col w₂ = col w₁ + 1 ∧ col w₃ = col w₂ + 1) :
    signedTransitions col 0 1 [w₀, w₁, w₂, w₃] =
      if (∀ k : Fin 3, ∃ w ∈ [w₀, w₁, w₂, w₃], col w = k) then 1 else 0 := by
  have hex : (∀ k : Fin 3, ∃ w ∈ [w₀, w₁, w₂, w₃], col w = k) ↔
      (∀ k : Fin 3, col w₀ = k ∨ col w₁ = k ∨ col w₂ = k ∨ col w₃ = k) := by
    simp
  rw [if_congr hex rfl rfl]
  have hrot : [w₀, w₁, w₂, w₃].rotate 1 = [w₁, w₂, w₃, w₀] := rfl
  rw [balance_signedTransitions_eq, hrot]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  generalize col w₀ = c₀ at *
  generalize col w₁ = c₁ at *
  generalize col w₂ = c₂ at *
  generalize col w₃ = c₃ at *
  fin_cases c₀ <;> fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃ <;>
    first
    | decide
    | (exfalso; revert h012; decide)
    | (exfalso; revert h013; decide)
    | (exfalso; revert h023; decide)
    | (exfalso; revert h123; decide)

end AhlbergHoffman.A2.Faces
