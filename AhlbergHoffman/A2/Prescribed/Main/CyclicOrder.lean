/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.CyclicOrder

/-!
# Proof of `AhlbergHoffman.A2.canonicalFamily_cyclic_order`

The statement is the same as that of `AhlbergHoffman/A2/Surface/Main/CyclicOrder.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Theorem A (iii)**. Under A2, for a countable set `S` of slopes with canonical
families `G r` (`r ∈ S`), almost surely, at every root, the ends of `G r₁, G r₂, G r₃` are in
counterclockwise order exactly when `r₁, r₂, r₃` are. -/
theorem canonicalFamily_cyclic_order (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (S : Set (Plane →L[ℝ] ℝ)) (hS : S.Countable)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ r ∈ S, IsCanonicalFamily P (G r) r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ r₁ ∈ S, ∀ r₂ ∈ S, ∀ r₃ ∈ S,
      (EndsCCW (G r₁ ω x) (G r₂ ω x) (G r₃ ω x) ↔ SlopeCCW r₁ r₂ r₃) :=
  by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  exact Prescribed.cyclic_order_extreme P hP μ hμ S hS
    (fun r hr => mem_extremeSlopes_of_isCanonicalFamily P hP μ hμ (hG r hr)) G hG

end AhlbergHoffman.A2.Prescribed.Main
