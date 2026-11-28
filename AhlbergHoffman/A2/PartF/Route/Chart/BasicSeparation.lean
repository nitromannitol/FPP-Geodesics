/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.PartA.SlopeSymmetryAux
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Separation of the reference slope

Rotate contact directions and apply the angular triangle
inequality twice, using the width bound in (C1).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace ChartAux

theorem angle_self_planeRot (d : Plane) :
    InnerProductGeometry.angle d (planeRot d) = Real.pi / 2 := by
  apply (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp
  rw [AhlbergHoffman.Convex.inner_eq]
  change d 0 * (-d 1) + d 1 * d 0 = 0
  ring

end ChartAux

theorem Route.F208 : Stmt.F208 := by
  intro P _ hP μ hμ Q hQ J hJ
  obtain ⟨q, hq, heq⟩ := (hQ.2.2.2.2 J.ρl hJ.1).1
  have hqeq : q = J.rStar := by
    ext x
    exact heq x
  refine ⟨hqeq ▸ hq, ?_⟩
  intro ρ hρ d hd d' hd'
  have hrot : planeRot d ∈ contactArc μ J.ρl := by
    refine ⟨?_, ?_⟩
    · rw [PartA.norm_planeRot]
      exact hd.1
    · calc
        μ.1 (planeRot d) = μ.1 d := (isShapeNorm_symmetric P hP.symmetric hμ d).1
        _ = J.ρl (planeRot d) := hd.2
  obtain ⟨c, _, w, hw, harc, _⟩ := hJ.2.2.2.2.2
  have hl : J.ρl ∈ J.arc μ := ⟨hJ.2.2.2.1, Or.inl rfl⟩
  have hdc := harc _ hl _ hrot
  have hdc' := harc _ hρ _ hd'
  have hsmall : InnerProductGeometry.angle (planeRot d) d' < Real.pi / 9 := by
    have ht := InnerProductGeometry.angle_le_angle_add_angle (planeRot d) c d'
    rw [InnerProductGeometry.angle_comm c d'] at ht
    linarith only [ht, hdc, hdc', hw]
  have hright := ChartAux.angle_self_planeRot d
  have hlow := InnerProductGeometry.angle_le_angle_add_angle d d' (planeRot d)
  have hupp := InnerProductGeometry.angle_le_angle_add_angle d (planeRot d) d'
  rw [InnerProductGeometry.angle_comm d' (planeRot d)] at hlow
  rw [InnerProductGeometry.angle_neg_right]
  constructor <;> linarith only [hlow, hupp, hright, hsmall]

end AhlbergHoffman.A2.PartF
