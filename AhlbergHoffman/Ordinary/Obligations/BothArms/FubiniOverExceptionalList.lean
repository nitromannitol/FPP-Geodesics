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
public import Mathlib.Data.EReal.Basic
public import AhlbergHoffman.Ordinary.Obligations.BothArms.JointBorelFormTest
public import AhlbergHoffman.Ordinary.Obligations.Contact.ExceptionalEntryMeasurable
public import AhlbergHoffman.Ordinary.Obligations.BothArms.FubiniOverExceptionalListAuxGeometry

/-!
# The test holds in an independent environment at every listed form

Source: Part I, Section 11 (for the negative of every listed form the compulsory-common-edge test of §9 holds in ω⁻: independence permits conditioning on ω⁺ and applying the fixed-form result entry by entry).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The test holds in an independent environment at every listed form** (Part I, Section 11). Under A1, for
`φ` continuous on `[lo, hi]` with values supporting forms and a countable set `D`, almost surely in a pair
`(ω⁺, ω⁻)` of independent configurations: whenever the entry `sup {s ∈ D | u_ab(s) < v}` of the list of `ω⁺` equals a
coefficient `r ∈ [lo, hi]`, the compulsory-common-edge test holds in `ω⁻` at the contact of `-φ r`. -/
theorem ae_prod_compulsoryEdgeTest_of_entry_eq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (lo hi : ℝ) (φ : ℝ → Plane →L[ℝ] ℝ)
    (hφ : ContinuousOn φ (Icc lo hi)) (hφs : ∀ s ∈ Icc lo hi, IsSupporting μ (φ s)) (D : Set ℝ)
    (hD : D.Countable) :
    ∀ᵐ p ∂(P.prod P), ∀ (x y : ℤ × ℤ) (v : ℚ) (r : ℝ), r ∈ Icc lo hi →
      (⨆ s ∈ D, if Filter.limsup (fun z : ℤ × ℤ => (passageTime p.1 x z : ℝ) - passageTime p.1 y z)
        (toContact (contactArc μ (φ s))) < ((v : ℚ) : ℝ) then (s : EReal) else ⊥) = (r : EReal) →
        ∀ X Q : Finset (ℤ × ℤ), ∃ e : Edge, (∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))) ∧
      ∀ᶠ z in toContact (contactArc μ (-φ r)), ∀ b ∈ X, (∃ w : grid.Walk b z, IsGeodesic p.2 w) ∧
        ∀ w : grid.Walk b z, IsGeodesic p.2 w → (e : Sym2 (ℤ × ℤ)) ∈ w.edges := by
  have hT := measurableSet_compulsoryEdgeTest μ lo hi φ hφ hφs
  rw [ae_all_iff]
  intro x
  rw [ae_all_iff]
  intro y
  rw [ae_all_iff]
  intro v
  filter_upwards [FubiniOverExceptionalListAux.ae_prod_mem_of_entry_eq P hT lo hi
    (fun s hs => by
      filter_upwards [FubiniOverExceptionalListAux.ae_compulsoryEdgeTest P hP μ hμ lo hi φ hφs hs] with ω hω
      exact ⟨hs, hω⟩)
    _ (measurable_entry μ φ D hD x y ((v : ℚ) : ℝ))] with p hp r hr he
  exact (hp r hr he).2

end AhlbergHoffman.Ordinary
