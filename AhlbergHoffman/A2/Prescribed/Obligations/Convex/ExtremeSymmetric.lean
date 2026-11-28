/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Statements.LatticeSymmetry
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSymmetricAux

/-!
# `E_*` is invariant under the lattice symmetries
Part II, (2.1); Part III, Section 5.1 (E_* is invariant under the lattice symmetries).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **`E_*` is invariant under the lattice symmetries** (Part II, (2.1); Part III, Section 5.1). -/
theorem extremeSlopes_symmetric (μ : PlaneNorm)
    (hsym : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x ∧ μ.1 (planeRefl x) = μ.1 x)
    (r : Plane →L[ℝ] ℝ) (hr : r ∈ extremeSlopes μ) :
    (∃ r' ∈ extremeSlopes μ, ∀ x : Plane, r' x = r (planeRot x)) ∧
      ∃ r' ∈ extremeSlopes μ, ∀ x : Plane, r' x = r (planeRefl x) := by
  refine ⟨⟨r.comp extremeSymmetricRotL, extremeSymmetric_comp_mem μ extremeSymmetricRotL
    (-extremeSymmetricRotL) (fun x => ?_) (fun x => ?_) (fun x => (hsym x).1) hr, fun x => rfl⟩,
    ⟨r.comp extremeSymmetricReflL, extremeSymmetric_comp_mem μ extremeSymmetricReflL
    extremeSymmetricReflL (fun x => ?_) (fun x => ?_) (fun x => (hsym x).2) hr, fun x => rfl⟩⟩
  · simp only [neg_apply, extremeSymmetricRotL_apply,
      extremeSymmetric_rot_rot, neg_neg]
  · simp only [neg_apply, map_neg, extremeSymmetricRotL_apply,
      extremeSymmetric_rot_rot, neg_neg]
  · simp [extremeSymmetricReflL_apply, extremeSymmetric_refl_refl]
  · simp [extremeSymmetricReflL_apply, extremeSymmetric_refl_refl]

end AhlbergHoffman.A2.Prescribed
