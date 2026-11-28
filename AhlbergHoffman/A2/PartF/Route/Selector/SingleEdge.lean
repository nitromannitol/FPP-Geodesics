/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Selector
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.AccumLabels
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.SidesChain
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Extremes
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder

/-!
# Existence and uniqueness of the single-edge selector

A cut-avoiding cylinder has a minimum.
Every ray has a Busemann slope; any two minima coalesce and have equal slopes.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

theorem Route.F604 : Stmt.F604 := by
  intro P _ hP μ _ Q hQ C hC J hJ O _
  have hs := NonCoalescenceAux.rStar_mem_net hQ hJ.1
  have hcan := (hC J.rStar (hQ.1 hs)).1
  filter_upwards [ae_isMetricConfig P hP, hcan.1.2.1,
    OneSidedLimitsAux.ae_every_ray_label P hP hQ ⟨J.ρl, hJ.1⟩ hC]
    with ω hω hcut hlabels
  intro w p hp hne hnon
  obtain ⟨g, hg, hmin⟩ := (PartD.exists_max_min_cyl_proof hω (hcut w) hne hnon).2
  obtain ⟨ρ, hlabel, hlin⟩ := hlabels w g hg.1
  have hgm : IsGammaMin C J ω w p g := ⟨hg, hmin⟩
  refine ⟨ρ, hlabel.1, ⟨hp, hne, hnon, g, hgm, hlin⟩, ?_⟩
  intro σ hσ
  obtain ⟨g', hg', hlin'⟩ := hσ.2.2.2
  exact PartA.slope_eq_of_busemannLinearTo_coalesce hlin' hlin
    (PartD.coalesce_of_endsLE_of_endsLE (hg'.2 g hg) (hmin g' hg'.1))

end AhlbergHoffman.A2.PartF
