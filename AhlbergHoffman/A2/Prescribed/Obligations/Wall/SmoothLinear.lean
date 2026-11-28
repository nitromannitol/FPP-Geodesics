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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.TerminalLimitLinear
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Infra.Shape.Theorem

/-!
# Smooth accumulation directions give linear asymptotes
Part II, Section 3.2 (the vertices of every ray test its accumulation directions; a smooth one gives the spatial linear asymptote).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Smooth accumulation directions give linear asymptotes** (Part II, Section 3.2). Almost surely,
for every ray `g` at every root and every smooth accumulation direction `u` of `g` with supporting form `r`, the
Busemann function of `g` is linear to `r`. -/
theorem ae_busemannLinearTo_of_smooth_dir (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ u ∈ dir g, ∀ r : Plane →L[ℝ] ℝ,
      supportSet μ ((μ.1 u)⁻¹ • u) = {r} → BusemannLinearTo ω g r := by
  filter_upwards [ae_field_linear_of_terminals P hP μ hμ, A2.ae_isMetricConfig P hP]
    with ω hF hM
  intro x g hg u hu r hr
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg.2
  obtain ⟨φ, hφ, hlim⟩ := hu.2.tendsto_subseq
  have hray := Glue.isRay_planar hM.1 hg.2
  have hz : Tendsto (fun n => ‖toPlane (g (φ n))‖) atTop atTop :=
    (Shape.tendsto_norm_toPlane_cofinite.comp hray.tendsto_cofinite).comp hφ.tendsto_atTop
  exact ⟨B, hB, hF u r hu.1 hr (fun n => g (φ n)) hz hlim B
    fun a b => (hB a b).comp hφ.tendsto_atTop⟩

end AhlbergHoffman.A2.Prescribed
