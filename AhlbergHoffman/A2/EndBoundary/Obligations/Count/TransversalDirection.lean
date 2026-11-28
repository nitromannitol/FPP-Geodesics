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
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.TransversalDirectionAux

/-!
# A lattice direction transversal to two groups
Part IV, Section 5.3 (for a prescribed pair of groups choose a lattice vector τ ≠ 0 whose direction is outside the two compact sets of possible arm directions; such a direction exists since each set lies in a closed arc of length less than π).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **A lattice direction transversal to two groups** (Part IV, Section 5.3). Two compact sets of
unit vectors, each on which some linear form is positive, do not cover the circle, and some nonzero lattice vector `τ` has
direction `τ / |τ|` outside both. -/
theorem exists_lattice_direction_avoiding (K₁ K₂ : Set Plane) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (_hS₁ : ∀ v ∈ K₁, ‖v‖ = 1) (_hS₂ : ∀ v ∈ K₂, ‖v‖ = 1)
    (hp₁ : ∃ ρ : Plane →L[ℝ] ℝ, ∀ v ∈ K₁, 0 < ρ v) (hp₂ : ∃ ρ : Plane →L[ℝ] ℝ, ∀ v ∈ K₂, 0 < ρ v) :
    ∃ τ : ℤ × ℤ, τ ≠ 0 ∧ unitDir τ ∉ K₁ ∧ unitDir τ ∉ K₂ := by
  obtain ⟨u, hu, hu₁, hu₂⟩ := transversal_exists_unit_not_mem K₁ K₂ hp₁ hp₂
  have hopen : IsOpen (K₁ ∪ K₂)ᶜ := (hK₁.union hK₂).isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen u (by simp [hu₁, hu₂])
  obtain ⟨τ, hτ0, hτ⟩ := transversal_exists_unitDir_near hu hε
  have hmem : unitDir τ ∈ (K₁ ∪ K₂)ᶜ := hball (by rwa [Metric.mem_ball, dist_eq_norm])
  exact ⟨τ, hτ0, fun h => hmem (Or.inl h), fun h => hmem (Or.inr h)⟩

end AhlbergHoffman.A2.EndBoundary
