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
import AhlbergHoffman.Ordinary.Obligations.Contact.OffsetEventAuxGeometry

/-!
# The offset events are measurable and covariant

Source: Part I, Section 8 (the offsets `H_a`: "countable terminal and finite-word tests, covariant by translation cofinality, including under ties").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The offset events are measurable and covariant** (Part I, Section 8). For a compact set `U` of directions, a
site `a` and a bound `h`, the event "for all sufficiently late terminals `z → U`, every simple geodesic from `a` to `z`
has all its vertices on or below the row of `a` within distance `h` of `a`" is measurable in the weights, and the event
at the translated site `a + y` for `ω` is the event at `a` for the translated weights. -/
theorem measurable_confinementEvent_and_shift (U : Set Plane) (hU : IsCompact U) (a : ℤ × ℤ) (h : ℝ) :
    MeasurableSet {ω : Config | ∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ h} ∧
    ∀ (y : ℤ × ℤ) (ω : Config),
      (∀ᶠ z in toContact U, ∀ p : grid.Walk (a + y) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ (a + y).2 → ‖toPlane (w - (a + y))‖ ≤ h) ↔
      (∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic (Shape.shift y ω) p →
        ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ h) := by
  refine ⟨OffsetEventAux.measurableSet_eventually_offsetTest U hU h a, fun y ω => ?_⟩
  change (∀ᶠ z in toContact U, OffsetEventAux.offsetTest h (a + y) z ω) ↔
    ∀ᶠ z in toContact U, OffsetEventAux.offsetTest h a z (Shape.shift y ω)
  simp only [OffsetEventAux.offsetTest_shift]
  refine ⟨fun H => (tendsto_add_toContact U hU y).eventually H, fun H => ?_⟩
  refine ((tendsto_add_toContact U hU (-y)).eventually H).mono fun z hz => ?_
  simpa using hz

end AhlbergHoffman.Ordinary
