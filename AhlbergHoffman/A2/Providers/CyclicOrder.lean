/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Set.Countable
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.PartA

/-!
# Proof of `AhlbergHoffman.A2.canonicalFamily_cyclic_order`

`PartA.ae_endsCCW_iff_slopeCCW` for each triple of `S`, on one event for the countable set
`S × S × S`.
-/

public section

open MeasureTheory

namespace AhlbergHoffman.A2.Providers.CyclicOrder

/-- **Cyclic order of canonical families.** Under A2, for a countable set `S` of slopes with canonical
families `G r` (`r ∈ S`), almost surely, at every root, the ends of `G r₁, G r₂, G r₃` are in
counterclockwise order exactly when `r₁, r₂, r₃` are. -/
theorem canonicalFamily_cyclic_order (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (S : Set (Plane →L[ℝ] ℝ)) (hS : S.Countable)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ r ∈ S, IsCanonicalFamily P (G r) r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ r₁ ∈ S, ∀ r₂ ∈ S, ∀ r₃ ∈ S,
      (EndsCCW (G r₁ ω x) (G r₂ ω x) (G r₃ ω x) ↔ SlopeCCW r₁ r₂ r₃) :=
  by
    have hT : (S ×ˢ S ×ˢ S).Countable := hS.prod (hS.prod hS)
    have h : ∀ᵐ ω ∂P, ∀ t ∈ S ×ˢ S ×ˢ S, ∀ x : ℤ × ℤ,
        (EndsCCW (G t.1 ω x) (G t.2.1 ω x) (G t.2.2 ω x) ↔ SlopeCCW t.1 t.2.1 t.2.2) := by
      rw [ae_ball_iff hT]
      intro t ht
      exact PartA.ae_endsCCW_iff_slopeCCW P hP (hG t.1 ht.1) (hG t.2.1 ht.2.1) (hG t.2.2 ht.2.2)
    filter_upwards [h] with ω hω x r₁ h₁ r₂ h₂ r₃ h₃
    exact hω (r₁, r₂, r₃) ⟨h₁, h₂, h₃⟩ x

end AhlbergHoffman.A2.Providers.CyclicOrder
