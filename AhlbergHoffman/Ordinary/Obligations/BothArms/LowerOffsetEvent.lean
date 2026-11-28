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
public import AhlbergHoffman.Infra.Shape.Cylinder
import AhlbergHoffman.Ordinary.Obligations.Contact.TranslateContact
import AhlbergHoffman.Ordinary.Obligations.BothArms.LowerOffsetEventAuxGeometry

/-!
# The lower offset events are measurable and covariant

Source: Part I, Section 13 (the marks require 2H_o(J), 2H_o(-J) < k: the finite offsets of (8.0) for J and for -J in the frame with reversed vertical coordinate and the same horizontal axis; they are countable terminal and finite-word tests, covariant by translation).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The lower offset events are measurable and covariant** (Part I, Section 13). For a compact set `U` of directions, a
site `a` and a bound `h`, the event "for all sufficiently late terminals `z → U`, every simple geodesic from `a` to `z`
has all its vertices on or above the row of `a` within distance `h` of `a`" is measurable in the weights, and the event
at the translated site `a + y` for `ω` is the event at `a` for the translated weights. -/
theorem measurable_confinementEventLower_and_shift (U : Set Plane) (hU : IsCompact U) (a : ℤ × ℤ) (h : ℝ) :
    MeasurableSet {ω : Config | ∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, a.2 ≤ w.2 → ‖toPlane (w - a)‖ ≤ h} ∧
    ∀ (y : ℤ × ℤ) (ω : Config),
      (∀ᶠ z in toContact U, ∀ p : grid.Walk (a + y) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, (a + y).2 ≤ w.2 → ‖toPlane (w - (a + y))‖ ≤ h) ↔
      (∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic (Shape.shift y ω) p →
        ∀ w ∈ p.support, a.2 ≤ w.2 → ‖toPlane (w - a)‖ ≤ h) := by
  refine ⟨LowerOffsetEventAux.measurableSet_eventually_lowerOffsetTest U hU h a, fun y ω => ?_⟩
  change (∀ᶠ z in toContact U, LowerOffsetEventAux.lowerOffsetTest h (a + y) z ω) ↔
    ∀ᶠ z in toContact U, LowerOffsetEventAux.lowerOffsetTest h a z (Shape.shift y ω)
  simp only [LowerOffsetEventAux.lowerOffsetTest_shift]
  refine ⟨fun H => (tendsto_add_toContact U hU y).eventually H, fun H => ?_⟩
  refine ((tendsto_add_toContact U hU (-y)).eventually H).mono fun z hz => ?_
  simpa using hz

end AhlbergHoffman.Ordinary
