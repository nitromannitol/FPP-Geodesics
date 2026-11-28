/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.DirectionFieldAux

/-!
# The direction field of the selected lines
Part IV, Section 6 ("mark the sites whose selected forward direction lies in the interior of J": the forward direction of the selected line is a random variable).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **The direction field of the selected lines** (Part IV, Section 6). Given a
selection of lines and opposite smooth singleton directions for every selected line (the conclusion of
`ae_opposite_singleton_directions`), there is a Borel, almost surely covariant field `d ω z` of unit vectors such that
at every occupied site `z` the forward arm has the single accumulation direction `d ω z` (and the backward arm
`-d ω z`) and its Busemann function is linear to a form whose contact arc is `{d ω z}`. -/
theorem exists_measurable_directionField (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ) (hqm : ∀ o k, Measurable fun ω => q ω o k)
    (hqc : ∀ ω z o k, q (latticeShift z ω) o k = q ω (o + z) k - z)
    (hql : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → q ω o 0 = o ∧ Function.Injective (q ω o) ∧
      IsBigeodesic ω (q ω o) ∧ ∃ hq : ∀ k, grid.Adj (q ω o k) (q ω o (k + 1)), HasBlockBounds ω (q ω o) hq)
    (hopp : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → ∃ (v : Plane) (r₁ r₂ : Plane →L[ℝ] ℝ),
      contactArc μ r₁ = {v} ∧ contactArc μ r₂ = {-v} ∧
      BusemannLinearTo ω (fun k : ℕ => q ω o k) r₁ ∧ BusemannLinearTo ω (fun k : ℕ => q ω o (-(k : ℤ))) r₂) :
    ∃ d : Config → ℤ × ℤ → Plane, (∀ z, Measurable fun ω => d ω z) ∧
      (∀ᵐ ω ∂P, ∀ w z : ℤ × ℤ, IsOccupied ω (z + w) → d (latticeShift w ω) z = d ω (z + w)) ∧
      ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, IsOccupied ω z → ∃ r₁ r₂ : Plane →L[ℝ] ℝ,
        dir (fun k : ℕ => q ω z k) = {d ω z} ∧ dir (fun k : ℕ => q ω z (-(k : ℤ))) = {-(d ω z)} ∧
        contactArc μ r₁ = {d ω z} ∧ contactArc μ r₂ = {-(d ω z)} ∧
        BusemannLinearTo ω (fun k : ℕ => q ω z k) r₁ ∧
        BusemannLinearTo ω (fun k : ℕ => q ω z (-(k : ℤ))) r₂ := by
  have hql' : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → q ω o 0 = o ∧ Function.Injective (q ω o) ∧
      IsBigeodesic ω (q ω o) :=
    hql.mono fun ω h o ho => by
      obtain ⟨a, b, c, -⟩ := h o ho
      exact ⟨a, b, c⟩
  have harms := directionField_ae_arms P hP μ hμ q hql' hopp
  refine ⟨fun ω z => limUnder atTop (fun k : ℕ => unitDir (q ω z (k : ℤ))), fun z =>
    directionField_measurable_limUnder (fun ω => q ω z) (fun k => hqm z k), ?_, ?_⟩
  · filter_upwards [harms, hql'] with ω hω hq w z hocc
    obtain ⟨hmet, hω⟩ := hω
    obtain ⟨v, r₁, r₂, he₁, -, ht₁, -⟩ := hω (z + w) hocc
    obtain ⟨-, hinj, hbig⟩ := hq (z + w) hocc
    have h1 : Tendsto (fun k : ℕ => unitDir (q (latticeShift w ω) z (k : ℤ))) atTop (𝓝 v) := by
      simp only [hqc ω w z]
      exact directionField_tendsto_sub hmet hbig hinj he₁ w
    exact h1.limUnder_eq.trans ht₁.limUnder_eq.symm
  · filter_upwards [harms] with ω hω z hocc
    obtain ⟨-, hω⟩ := hω
    obtain ⟨v, r₁, r₂, he₁, he₂, ht₁, hc₁, hc₂, hl₁, hl₂⟩ := hω z hocc
    have hd : limUnder atTop (fun k : ℕ => unitDir (q ω z (k : ℤ))) = v := ht₁.limUnder_eq
    refine ⟨r₁, r₂, ?_⟩
    simp only [hd]
    exact ⟨he₁, he₂, hc₁, hc₂, hl₁, hl₂⟩

end AhlbergHoffman.A2.EndBoundary
