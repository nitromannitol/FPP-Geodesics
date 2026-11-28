/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Colors.AreaPermAux

/-!
# Permutation invariance of the three-colour area
Part II, Section 5.1 (permutation invariance of the area).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Permutation invariance of the three-colour area** (Part II, Section 5.1). Permuting the
three potentials does not change the area of the offsets giving three strict colours on a face: the offsets of
the permuted problem are related to the old ones by an integer linear map of determinant `±1` (after subtracting
the new first offset). -/
theorem faceArea_perm (φ : Fin 3 → ℤ × ℤ → ℝ) (σ : Equiv.Perm (Fin 3)) (W : List (ℤ × ℤ)) :
    faceArea (φ (σ 0)) (φ (σ 1)) (φ (σ 2)) W = faceArea (φ 0) (φ 1) (φ 2) W := by
  unfold faceArea
  rw [areaPerm_set φ σ W]
  exact areaPerm_volume_preimage _ _ _ (fun h => by simpa using σ.symm.injective h)
    (fun h => by simpa using σ.symm.injective h) (fun h => by simpa using σ.symm.injective h) _

end AhlbergHoffman.A2.Faces
