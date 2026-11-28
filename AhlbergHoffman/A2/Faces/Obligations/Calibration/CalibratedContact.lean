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
public import AhlbergHoffman.A2.Faces.Obligations.Calibration.CalibratedContactAux

/-!
# Calibrated rays have directions in the contact arc
Part II, Lemma 2.2 and Section 2 (lem:cocycle, last sentence of the proof: rooted shape gives r = μ at every accumulation direction of a calibrated ray).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Calibrated rays have directions in the contact arc** (Part II, Lemma 2.2 and Section 2). On a
configuration with rooted shape `μ`, if a dominated additive cocycle with linear asymptote `r` calibrates a ray,
then every direction of the ray lies in the contact arc of `r`. -/
theorem dir_subset_contactArc_of_calibrates (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (b : ℤ × ℤ → ℤ × ℤ → ℝ) (hb : IsCocycle b) (hdom : IsDominated ω b) (r : Plane →L[ℝ] ℝ)
    (hr : Tendsto (fun z : ℤ × ℤ => |b 0 z - r (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (hg : g ∈ rays ω x) (hcal : Calibrates ω b g) :
    dir g ⊆ contactArc μ r := by
  -- domination is not needed: only the cocycle identity, calibration and the asymptote are used
  have _ := hdom
  have hesc : Tendsto g atTop cofinite := R418.Trap.tendsto_cofinite_of_mem_rays hω.1.1 hg
  exact calibratedContact_dir_subset μ r g (Shape.tendsto_norm_toPlane_cofinite.comp hesc)
    (calibratedContact_tendsto μ ω hω b hb r hr x g hg hcal)

end AhlbergHoffman.A2.Faces
