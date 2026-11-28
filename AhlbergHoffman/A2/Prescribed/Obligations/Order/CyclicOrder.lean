/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.CyclicOrderAux

/-!
# Circular order of canonical families
Part III, Lemma 3.1 and Section 3 (lem:quad), with the orientation sign of `slopeCCW_of_ae_endsCCW`.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Circular order of canonical families** (Part III, Lemma 3.1 and Section 3, `lem:quad`, with the
orientation fixed by `slopeCCW_of_ae_endsCCW`). For countably many extreme slopes with canonical families, almost
surely, at every root, three rays of these families are in counterclockwise order of ends exactly when their slopes
are in counterclockwise order. -/
theorem cyclic_order_extreme (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (S : Set (Plane →L[ℝ] ℝ)) (hS : S.Countable)
    (hSE : S ⊆ extremeSlopes μ) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ r ∈ S, IsCanonicalFamily P (G r) r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ r₁ ∈ S, ∀ r₂ ∈ S, ∀ r₃ ∈ S,
      (EndsCCW (G r₁ ω x) (G r₂ ω x) (G r₃ ω x) ↔ SlopeCCW r₁ r₂ r₃) := by
  filter_upwards [cyclicAux_ae_agree_or_reverse P hP μ hμ S hS hSE G hG,
    cyclicAux_ae_endsCCW_of_slopeCCW P hP μ hμ S hS hSE G hG] with ω hAR hK x r₁ h₁ r₂ h₂ r₃ h₃
  refine ⟨fun he => ?_, hK x r₁ h₁ r₂ h₂ r₃ h₃⟩
  rcases hAR x with hA | hR
  · exact (hA r₁ h₁ r₂ h₂ r₃ h₃).1 he
  · exact (hR r₃ h₃ r₂ h₂ r₁ h₁).1 (hK x r₃ h₃ r₂ h₂ r₁ h₁ ((hR r₁ h₁ r₂ h₂ r₃ h₃).1 he))

end AhlbergHoffman.A2.Prescribed
