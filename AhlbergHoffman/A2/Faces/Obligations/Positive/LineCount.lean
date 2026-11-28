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
public import AhlbergHoffman.A2.Faces.Obligations.Positive.LineCountAux

/-!
# The signed count along the joined line is one
Part II, Section 5.3 (prop:positive-area#signed-count-one: the signed count of a-to-d transitions along the line is one); Part IV, Section 4.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The signed count along the joined line is one** (Part II, Section 5.3). Along a line whose
vertices for `n ≤ 0` have colours in `{a, d}` with colour `a` far out, and whose vertices for `n ≥ 1` have colours in
`{b, d}` with colour `b` far out, and one of the two central vertices has colour `d`, the signed number of
`a → d` transitions (minus `d → a`) is exactly one. -/
theorem finsum_lineTransition_eq_one (ℓ : ℤ → ℤ × ℤ) (col : ℤ × ℤ → Fin 3)
    (hA : ∀ n : ℤ, n ≤ 0 → col (ℓ n) ≠ 1) (hB : ∀ n : ℤ, 1 ≤ n → col (ℓ n) ≠ 0)
    (hAt : ∃ K : ℤ, ∀ n : ℤ, n ≤ -K → col (ℓ n) = 0)
    (hBt : ∃ K : ℤ, ∀ n : ℤ, K ≤ n → col (ℓ n) = 1)
    (hd : col (ℓ 0) = 2 ∨ col (ℓ 1) = 2) :
    ∑ᶠ n : ℤ, ((if col (ℓ n) = 0 ∧ col (ℓ (n + 1)) = 2 then 1 else 0) -
      (if col (ℓ n) = 2 ∧ col (ℓ (n + 1)) = 0 then 1 else 0) : ℤ) = 1 :=
  lineCountAux_finsum_eq_one (fun n => col (ℓ n)) hA hB hAt hBt hd

end AhlbergHoffman.A2.Faces
