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
public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux
public import AhlbergHoffman.Bigeo.Core.Konig
public import AhlbergHoffman.Ordinary.Obligations.BothArms.MeasurableBranchingEventAuxGeometry

/-!
# Branching vertices are a Borel event

Source: Part I, Section 10 (a branching vertex is a Borel event: closed tests in weights and centred two-sided words, compact projection).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Branching vertices are a Borel event** (Part I, Section 10). For every site `x`, the event that two injective
bigeodesics through `x` share their past (`p i = q i` for `i ≤ 0`) and leave `x` by different steps (`p 1 ≠ q 1`) is
measurable for the product σ-algebra of the configuration space. -/
theorem measurableSet_exists_branching (x : ℤ × ℤ) :
    MeasurableSet {ω : Config | ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic ω p ∧
      Function.Injective q ∧ IsBigeodesic ω q ∧ p 0 = x ∧ q 0 = x ∧ (∀ i : ℤ, i ≤ 0 → p i = q i) ∧
      p 1 ≠ q 1} := by
  exact MeasurableBranchingEventAux.measurableSet_branching x

end AhlbergHoffman.Ordinary
