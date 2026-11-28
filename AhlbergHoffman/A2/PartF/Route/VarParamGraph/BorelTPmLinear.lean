/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelTPmLinearAux
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.Extension.Surface.AllRaysBusemannLinear
public import AhlbergHoffman.A2.Surface.Main.SlopeSetCompact
public import AhlbergHoffman.A2.Core.Metric

/-!
# Linearity of marked cocycles and the location of tight rays

Uniform all-ray linearity passes through the
continuous extension and affine interpolation. Calibration and the shape
estimate confine directions to the contact arc. Smoothness of the marked slope
identifies the supporting slope of every tight ray; the characterization of labels locates its end.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F744 (hF708 : Stmt.F708) (hF711 : Stmt.F711)
    (hF617 : Stmt.F617) (hF530 : Stmt.F530) (hF220 : Stmt.F220) : Stmt.F744 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  filter_upwards [all_rays_busemann_linear P hP μ hμ,
    hF708 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hF711 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hF617 P hP hμ hQ hC hJ hO,
    hF530 P hP hμ hQ hC hJ hO,
    hF220 P hP hμ hQ hC hJ hO,
    hD.at_family, hD.continuous_on_nodes, hD.affine_on_gaps,
    PartA.ae_uniformShape_of_assumptionA2 P hP hμ, ae_isMetricConfig P hP]
    with ω hall hlen hadd heq hsm hend hat hc haff hU hmet
  intro ρ hρ u hu x
  have hlabel : ∀ g ∈ varFamily C J O ω ρ, BusemannLinearTo ω g ρ := by
    intro g hg
    exact VarParamGraphAux.family_busemannLinearTo
      (fun y => ⟨(hend ρ ⟨hρ.1.1, hρ.1.2.1⟩ y).1.1,
        (hend ρ ⟨hρ.1.1, hρ.1.2.1⟩ y).2.1⟩)
      (heq ρ hρ.1.1 hρ.1.2.1) hg
  have hlinear (v : ℝ) (hv : v ∈ Icc 0 (D.L ω ρ)) (y : Vertex) :
      ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ z : Vertex, N ≤ ‖toPlane z‖ →
        |D.b ω ρ v y (y + z) - ρ (toPlane z)| ≤ ε * ‖toPlane z‖ := by
    intro ε hε
    obtain ⟨N, hN⟩ := hall.2 y ε hε
    refine ⟨N, fun z hz => ?_⟩
    apply VarParamGraphAux.bound_on_marked_interval (hlen ρ hρ).2.1
      (hlen ρ hρ).2.2.1 (hlen ρ hρ).2.2.2.1 (hat ρ hρ) (hc ρ hρ) (haff ρ hρ)
      y (y + z) (ρ (toPlane z)) (ε * ‖toPlane z‖) ?_ hv
    intro g hg
    obtain ⟨B, hB, hbound⟩ := hN (g 0) g hg.1
    have he := R418.isBusemann_unique hB (isBusemann_rayCocycle hg.1)
    rw [he] at hbound
    exact hbound ρ (hlabel g hg) z hz
  refine ⟨hlinear u hu x, ?_⟩
  intro γ hγ
  have hsupp : IsSupporting μ ρ :=
    (slopeSet_subset_isCompact_symmetric P hP μ hμ).1 hρ.1.1
  have hγlabel := VarParamGraphAux.tight_label_of_linear hmet hU hall.1 hsupp
    (hsm hρ.1).1.1.1 (hadd ρ hρ u hu).1 (by
      simpa only [zero_add] using hlinear u hu 0) hγ
  exact ⟨hγlabel, (heq ρ hρ.1.1 hρ.1.2.1 x) ▸ hγlabel⟩

end AhlbergHoffman.A2.PartF
