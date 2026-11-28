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
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.LineWinding
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.Infra.Planar.Cocycle
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Faces.Obligations.Positive.ConeFarFieldAuxSeparation

/-!
# Far points outside a thickened cone are on one side of the line
Part II, Section 5.3 (prop:positive-area.b#cone-contains-line, #V-in-cone: a translated cone contains the line and its open complement is connected).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Far points outside a thickened cone are on one side of the line** (Part II, Section 5.3). Let the two
geodesic rays forming a line from a common root have all their limit directions in a compact connected set `S` of
unit vectors (an arc) whose `ε`-neighbourhood lies in an open half plane `{⟨u, w⟩ > 0}`. Then all lattice points far
enough from the origin and at angular distance at least `ε` from `S` lie on the same side (left or not) of the line. -/
theorem isLeftOf_iff_of_far_outside_cone (ω : Config) (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp)
    (S : Set Plane) (hS : IsCompact S) (hS1 : ∀ u ∈ S, ‖u‖ = 1) (hSc : IsConnected S) (w : Plane)
    (hw : ‖w‖ = 1) (ε : ℝ) (hε : 0 < ε) (hSw : ∀ u ∈ S, ε < inner ℝ u w) (hdm : dir Rm ⊆ S) (hdp : dir Rp ⊆ S) :
    ∃ R : ℝ, ∀ z z' : ℤ × ℤ, R ≤ ‖toPlane z‖ → R ≤ ‖toPlane z'‖ →
      ε ≤ Metric.infDist (unitDir z) S → ε ≤ Metric.infDist (unitDir z') S →
        (Planar.IsLeftOf (Planar.lineOfRays Rm Rp) z ↔ Planar.IsLeftOf (Planar.lineOfRays Rm Rp) z') := by
  by_cases heq : Rm = Rp
  · exact (hne heq).elim
  let K : Set Plane := Metric.sphere (0 : Plane) 1 ∩ {u | ε ≤ Metric.infDist u S}
  have hK : IsCompact K := (isCompact_sphere (0 : Plane) 1).inter_right
    (isClosed_le continuous_const (Metric.continuous_infDist_pt S))
  have hK1 : ∀ u ∈ K, ‖u‖ = 1 := fun u hu => by
    simpa only [Metric.mem_sphere, dist_zero_right] using hu.1
  have hKS : Disjoint K S := Set.disjoint_left.mpr (by
    intro u hu huS
    have hd : ε ≤ Metric.infDist u S := hu.2
    rw [Metric.infDist_zero_of_mem huS] at hd
    exact (not_le_of_gt hε) hd)
  obtain ⟨R, hR⟩ := coneFarField_compact_exterior
    (Glue.isRay_planar hω.1 hRm.2).injective (Glue.isRay_planar hω.1 hRp.2).injective
    hS hS1 hSc hw (fun u hu => by rw [real_inner_comm]; exact hε.trans (hSw u hu))
    hdm hdp hK hK1 hKS
  refine ⟨max R 1, fun z z' hz hz' hd hd' => ?_⟩
  have hunit (v : ℤ × ℤ) (hv : max R 1 ≤ ‖toPlane v‖) : unitDir v ∈ Metric.sphere (0 : Plane) 1 := by
    have hvpos : 0 < ‖toPlane v‖ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hv)
    have hn : ‖unitDir v‖ = 1 := by
      rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hvpos)]
    simpa only [Metric.mem_sphere, dist_zero_right] using hn
  exact hR z z' ((le_max_left _ _).trans hz) ((le_max_left _ _).trans hz')
    ⟨hunit z hz, hd⟩ ⟨hunit z' hz', hd'⟩

end AhlbergHoffman.A2.Faces
