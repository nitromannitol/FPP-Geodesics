/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.Confine
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.SidesChain

/-!
# Negative chart rays lie in their wedge

The sandwich on the closed endpoint bin and the
separation of its lower endpoint from the cut give the claim. The deterministic wedge API
then contains every vertex of the ray. The endpoint bin bounds come from the strict monotonicity of the horizontal chart.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F235 (hF212 : Stmt.F212) (hF210 : Stmt.F210) (hF230 : Stmt.F230) :
    Stmt.F235 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  have hj := hJ.isChartArc
  have hl : J.ρl ∈ J.arc μ := ⟨hj.2.2.2.1, Or.inl rfl⟩
  have hr : J.ρr ∈ J.arc μ := ⟨hj.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  have hlt := hF230 hj.2.2.2.2.2 _ hl _ hr (Or.inl ⟨rfl, hj.2.2.1.symm⟩)
  filter_upwards [hF212 P hP hμ hQ hC hj, hF210 P hP hμ hQ hC hj] with ω hbin hchain
  intro z g hg ρ hρ hneg hlin
  have hs := (hbin z _ ⟨hj.1, hl⟩ _ ⟨hj.2.1, hr⟩ hlt g hg).mpr
    ⟨ρ, hρ, ⟨hneg, ConeConfinementAux.chart_r_mem_Icc hF230
      hj.2.2.2.1 hj.2.2.2.2.1 hj.2.2.2.2.2 hneg⟩, hlin⟩
  refine ⟨hs, ?_⟩
  intro hm ha hb he hext k
  have hc := hchain z _ ⟨hj.1, hl⟩ _ ⟨hj.2.1, hr⟩ hlt
  have hne := NonCoalescenceAux.not_coalesce_of_endsLT hc.2.2.2.2.1
  exact ConeConfinementAux.range_subset_wedge_of_cut_sandwich hm ha hb hg he hext
    hne hs.1 hs.2 (mem_range_self k)
end AhlbergHoffman.A2.PartF
