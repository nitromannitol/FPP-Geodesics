/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.TerminalLimitLinear
public import AhlbergHoffman.A2.Prescribed.Obligations.Terminal.PrefixLimitNonempty
public import AhlbergHoffman.A2.Prescribed.Obligations.Terminal.CalibratingLimitField
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.LinearExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.RealizeTangentAux

/-!
# Every tangent form is realized by a ray at every root
Part III, Section 5.1 (subsec:probe: pathwise realization of every tangent form "by the rear evaluation", through eq:cal-upper and eq:cofinal-bounds).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Every tangent form is realized by a ray at every root** (Part III, Section 5.1). Almost surely, at
every root `x` and for every tangent form `r` of the dual ball there is a ray `g` from `x` whose Busemann function is
linear to `r`. (The exceptional set does not depend on `r`: this is a pathwise statement.) -/
theorem ae_exists_ray_busemannLinearTo_of_isTangent (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ r : Plane →L[ℝ] ℝ, IsTangent μ r →
      ∃ g ∈ rays ω x, BusemannLinearTo ω g r := by
  filter_upwards [ae_isMetricConfig P hP, ae_field_linear_of_terminals P hP μ hμ,
    ae_rays_busemannLinear_extreme P hP μ hμ] with ω hω hlin hext
  intro x r hr
  obtain ⟨u, hu1, hsupp⟩ := realizeTangent_exists_unit_supportSet hr
  obtain ⟨g, hg⟩ := prefixLimitSet_nonempty ω hω {u} isCompact_singleton (singleton_nonempty u)
    (fun v hv => by rw [Set.mem_singleton_iff.mp hv]; exact hu1) x
  obtain ⟨hgray, z, b, hz, hbc, hbd, hbcal, hblim⟩ := exists_calibrating_limit_field ω hω {u}
    (singleton_nonempty u) (fun v hv => by rw [Set.mem_singleton_iff.mp hv]; exact hu1) x g hg
  obtain ⟨hz1, hz2⟩ := realizeTangent_tendsto_of_terminalFilter hz
  have hbr := hlin u r hu1 hsupp z hz1 hz2 b hblim
  obtain ⟨ρ, -, hρ, -⟩ := hext x g hgray
  exact ⟨g, hgray, realizeTangent_busemannLinearTo_of_field hgray hbc hbd hbcal hbr hρ⟩

end AhlbergHoffman.A2.Prescribed
