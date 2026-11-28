/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Obligations.Area.PositiveAncestors
public import AhlbergHoffman.A2.Faces.Obligations.Area.PositiveCommonSlope
public import AhlbergHoffman.A2.Faces.Obligations.Area.NoTripleAux

/-!
# Three distinct ends are incompatible with vanishing face area
Part II, Section 5.3 (subsec:positive, conditions (a) and (b)), Part III, Sections 4.2 and 4.3 (three ends within a sign give positive area by (b); a third end with a finite-ancestor family gives positive area by (a)); Part II, Section 5.1; Part IV, Section 5.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Three distinct ends are incompatible with vanishing face area** (Part II, Section 5.3; Part III, Sections 4.2 and 4.3). On a configuration with rooted shape, let `H i` be represented ends with Busemann functions `B i`, such that the
face supremum `H_F` of the collection vanishes on every unit face. Then no three pairwise non-coalescing members `i, j, k`
satisfy (a) the family `H k` has finite ancestor sets, or (b) all three Busemann functions are linear to one
supporting form. -/
theorem false_of_faceSup_eq_zero_of_three_ends (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    {ι : Type*} (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (hzero : ∀ c : ℤ × ℤ, faceSup ω H B (unitFace c) = 0) (i j k : ι)
    (hij : ¬ Coalesce (H i 0) (H j 0)) (hjk : ¬ Coalesce (H j 0) (H k 0))
    (hik : ¬ Coalesce (H i 0) (H k 0)) :
    ((∀ y : ℤ × ℤ, (ancestors (H k) y).Finite) → False) ∧
      ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → BusemannLinearTo ω (H i 0) r →
        BusemannLinearTo ω (H j 0) r → BusemannLinearTo ω (H k 0) r → False := by
  have hmet : IsMetricConfig ω := hω.isMetricConfig
  refine ⟨fun hfin => ?_, fun r hr hla hlb hld => ?_⟩
  · obtain ⟨c, hc⟩ := exists_faceArea_pos_of_finite_ancestors ω hmet (H i) (H j) (H k)
      (B i) (B j) (B k) (hH i) (hH j) (hH k) (hB i) (hB j) (hB k) hij hjk hik hfin
    exact noTriple_false_of_faceArea_pos ω hmet H B hH hB i j k hij hjk hik c (hzero c) hc
  · obtain ⟨c, hc⟩ := exists_faceArea_pos_of_common_slope μ ω hω (H i) (H j) (H k)
      (B i) (B j) (B k) (hH i) (hH j) (hH k) (hB i) (hB j) (hB k) hij hjk hik r hr hla hlb hld
    exact noTriple_false_of_faceArea_pos ω hmet H B hH hB i j k hij hjk hik c (hzero c) hc

end AhlbergHoffman.A2.Faces
