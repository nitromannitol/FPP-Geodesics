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
public import AhlbergHoffman.R418.Rayb.Cocycle
public import AhlbergHoffman.A2.Faces.Obligations.Cone.AncestorsInConeAux

/-!
# Only finitely many ancestors of a site lie in a translated cone
Part IV, Section 4 (each c-vertex z in U is an ancestor of one of finitely many boundary vertices w with B_c(w, z) = -T(w, z); eq:cone-positive at these fixed vertices excludes all sufficiently remote z in the translated cone).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Only finitely many ancestors of a site lie in a translated cone** (Part IV, Section 4).
Let `H` be an end represented from every site, with Busemann function `B`, and suppose that for every site `w` the function
`B(w, ·)` is positive at all sufficiently remote sites of the translated cone `p + C` (`eq:cone-positive`). Then, for every
`w`, only finitely many sites of `p + C` are ancestors of `w`, that is, have a representative through `w`. -/
theorem finite_ancestors_in_translatedCone (ω : Config) (H : ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℤ × ℤ → ℤ × ℤ → ℝ) (hH : IsRepresentedEnd ω H) (hB : IsBusemann ω (H 0) B)
    (C : Set Plane) (p : Plane)
    (hpos : ∀ w : ℤ × ℤ, ∃ R : ℝ, ∀ z : ℤ × ℤ, R ≤ ‖toPlane z‖ → toPlane z - p ∈ C → 0 < B w z)
    (w : ℤ × ℤ) :
    {z : ℤ × ℤ | toPlane z - p ∈ C ∧ z ∈ ancestors H w}.Finite := by
  obtain ⟨R, hR⟩ := hpos w
  refine (ancCone_finite_norm_lt R).subset ?_
  rintro z ⟨hzC, k, hk⟩
  by_contra hnot
  have hRz : R ≤ ‖toPlane z‖ := not_lt.mp hnot
  have hBw := hR z hRz hzC
  have hBz : IsBusemann ω (H z) B := R418.IsBusemann.of_coalesce hB (hH.coalesce 0 z)
  have hcal := R418.isBusemann_calibration hBz (hH.isRay z) (Nat.zero_le k)
  rw [hH.apply_zero z, hk] at hcal
  have hzz : B z z = 0 := by
    have := R418.isBusemann_add hB z z z
    linarith
  have hadd := R418.isBusemann_add hB z w z
  have hT : (0 : ℝ) ≤ (passageTime ω z w : ℝ) := NNReal.coe_nonneg _
  linarith

end AhlbergHoffman.A2.Faces
