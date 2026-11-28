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
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Faces.Obligations.Positive.CalibratedLimitAux

/-!
# The calibration identity contradicts the contact arc
Part II, Section 5.3 (prop:positive-area.b#escaping-sequence, #calibration-identity, #contradiction: B_d(w, z) = -T(w, z) gives r(v) = -mu(v), whereas r(v) = mu(v) > 0).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The calibration identity contradicts the contact arc** (Part II, Section 5.3). Let `B` be the
Busemann function of a represented end, linear to `r`, on a configuration with rooted shape `μ`. Suppose infinitely
many distinct sites are ancestors of a finite set `W_f` of sites, and one of the directions of these sites accumulates
at a point `v` of the contact arc of `r`. This is impossible: calibration gives `B(w, z) = -T(w, z)`, so `r(v) = -μ(v)`,
while `r(v) = μ(v) > 0`. -/
theorem false_of_calibrated_ancestors_in_arc (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (r : Plane →L[ℝ] ℝ) (H : ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : IsRepresentedEnd ω H) (hB : IsBusemann ω (H 0) B)
    (hlin : Tendsto (fun y : ℤ × ℤ => |B 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (Wf : Finset (ℤ × ℤ)) (zs : ℕ → ℤ × ℤ) (hzs : Function.Injective zs)
    (hanc : ∀ n, ∃ w ∈ Wf, zs n ∈ ancestors H w) (v : Plane)
    (hv : MapClusterPt v atTop (fun n => unitDir (zs n))) (hvS : v ∈ contactArc μ r) : False := by
  have hlim := calibratedLimit_tendsto_abs_add μ ω hω r H B hH hB hlin Wf zs hzs hanc
  obtain ⟨ψ, hψ, hconv⟩ := hv.tendsto_subseq
  have h1 := (((r.continuous.add (Convex.continuous_seminorm μ.1)).abs).tendsto v).comp hconv
  have h2 := hlim.comp hψ.tendsto_atTop
  have h4 : r v + μ.1 v = 0 := abs_eq_zero.1 (tendsto_nhds_unique h1 h2)
  obtain ⟨hv1, hv2⟩ := hvS
  have h5 : μ.1 v = 0 := by linarith
  rw [μ.2 v h5, norm_zero] at hv1
  exact zero_ne_one hv1

end AhlbergHoffman.A2.Faces
