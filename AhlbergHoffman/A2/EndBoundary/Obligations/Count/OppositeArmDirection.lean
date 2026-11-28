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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.OppositeArmDirectionAux

/-!
# The opposite arm is directed to `-u`
Part IV, Section 5.3 (if one arm has smooth singleton contact {u} with form r, for a direction h of the opposite arm calibration towards the root gives r(h) = -μ(h), so -h ∈ S_r = {u}).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **The opposite arm is directed to `-u`** (Part IV, Section 5.3). On a configuration with
rooted shape `μ`, let `q` be a bigeodesic whose forward arm has a Busemann function asymptotically linear to a form `r`
whose contact arc is the single direction `u`. Then every accumulation direction of the backward arm is `-u`. -/
theorem dir_oppositeArm_subset_neg (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω) (q : ℤ → ℤ × ℤ)
    (hinj : Function.Injective q) (hbi : IsBigeodesic ω q) (r : Plane →L[ℝ] ℝ)
    (hlin : BusemannLinearTo ω (fun k : ℕ => q k) r) (u : Plane) (hu : contactArc μ r = {u}) :
    ∀ h ∈ dir (fun k : ℕ => q (-(k : ℤ))), h = -u := by
  obtain ⟨B, hB, hlinB⟩ := hlin
  intro h hh
  obtain ⟨hh1, hhc⟩ := hh
  have hzs : Function.Injective (fun k : ℕ => q (-(k : ℤ))) :=
    hinj.comp (neg_injective.comp Nat.cast_injective)
  have hlim := oppArmDir_tendsto_abs_add μ ω hω r B hlinB (q 0) (fun k : ℕ => q (-(k : ℤ))) hzs
    (fun n => oppArmDir_busemann_back hbi hB n)
  have hmem := oppArmDir_neg_mem_contactArc μ r _ hlim h hh1 hhc
  rw [hu] at hmem
  have hneg : -h = u := hmem
  rw [← hneg, neg_neg]

end AhlbergHoffman.A2.EndBoundary
