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
public import AhlbergHoffman.Ordinary.Obligations.Inputs.LatticeSymmetryAuxGeometry

/-!
# Lattice symmetry of the shape norm

Source: Part I, Section 2 (the shape theorem gives a lattice-symmetric norm), Part I, Sections 6 and 8.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Lattice symmetry of the shape norm** (Part I, Section 2). For i.i.d. weights, the shape norm is invariant under
the coordinate swap and under the reflection of the first coordinate (hence under every signed permutation). -/
theorem shapeNorm_swap_and_reflect (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (x : Plane) :
    μ.1 (!₂[x 1, x 0]) = μ.1 x ∧ μ.1 (!₂[-x 0, x 1]) = μ.1 x := by
  open LatticeSymmetryAux in
  exact ⟨shapeNorm_comp_eq hPF swapIso (by rfl) (fun z => rfl) swapL toPlane_swap norm_swapL hμ x,
    shapeNorm_comp_eq hPF reflIso (by simp [reflIso, reflEquiv]) (by simp [reflIso, reflEquiv])
      reflL toPlane_refl norm_reflL hμ x⟩

end AhlbergHoffman.Ordinary
