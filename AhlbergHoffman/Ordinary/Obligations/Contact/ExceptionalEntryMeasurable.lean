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
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Ordinary.Obligations.Contact.WidthMeasurable

/-!
# The entries of the list (8.5) are measurable

Source: Part I, Section 8 ("These entries are measurable by countable terminal tests").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The entries of the list (8.5) are measurable** (Part I, Section 8). For a family `φ` of forms, a countable set `D` of
coefficients, two sites and a threshold `v`, the entry `sup {s ∈ D | u_ab(s) < v}` (the value `⊥` when the set is empty)
is a measurable function of the weights. -/
theorem measurable_entry (μ : PlaneNorm) (φ : ℝ → Plane →L[ℝ] ℝ) (D : Set ℝ) (hD : D.Countable)
    (a b : ℤ × ℤ) (v : ℝ) :
    Measurable (fun ω : Config => ⨆ s ∈ D,
      if Filter.limsup (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω b z)
          (toContact (contactArc μ (φ s))) < v then (s : EReal) else ⊥) := by
  classical
  apply Measurable.biSup D hD
  intro s _
  have hwidth := (measurable_limsup_sub_and_shift (contactArc μ (φ s))
    (Convex.isCompact_contactArc (μ := μ.1) (φ s)) a b).1
  exact Measurable.ite (measurableSet_lt hwidth measurable_const)
    measurable_const measurable_const

end AhlbergHoffman.Ordinary
