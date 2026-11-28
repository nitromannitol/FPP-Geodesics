/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.BasicHomeomorph
public import AhlbergHoffman.A2.PartC.WedgeAux.Additivity
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurableOrder

/-! # The cut-order sandwich places rays in the wedge -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace ConeConfinementAux

theorem range_subset_wedge_of_cut_sandwich {ω : Config} {z : Vertex} {E a b g e : Ray}
    (hω : IsMetricConfig ω) (ha : a ∈ rays ω z) (hb : b ∈ rays ω z)
    (hg : g ∈ rays ω z) (he : e ∈ rays ω z)
    (hext : a = b ∨ EndsCCW b e a) (hEa : ¬ Coalesce a E)
    (h₁ : PartD.EndsLE E a g) (h₂ : PartD.EndsLE E g b) :
    range g ⊆ wedge a b e hω ha hb he hext := by
  rcases h₁ with h | h | h
  · have heq := eq_of_coalesce_of_mem_rays hω ha hg h
    simpa only [← heq] using PartC.range_left_subset_wedge hω ha hb he hext
  · exact False.elim (hEa h)
  · rcases h₂ with h₂ | h₂ | h₂
    · have heq := eq_of_coalesce_of_mem_rays hω hg hb h₂
      simpa only [heq] using PartC.range_right_subset_wedge hω ha hb he hext
    · have hh := PartD.flowOrd_third h₂ h
      exact False.elim (hh.left_ne_right rfl)
    · have hmid := PartB.Transfer.endsCCW_trans_at_cut h h₂
      have ht := PartC.treeSBtw_of_endsCCW hω ha hg hb hmid
      rcases hext with heq | hext
      · subst b
        exact False.elim (hmid.left_ne_right rfl)
      · exact PartC.range_middle_subset_wedge hω ha hg hb he hext ht
end ConeConfinementAux

theorem Route.F234 (hF211 : Stmt.F211) (hF210 : Stmt.F210) (hF230 : Stmt.F230) :
    Stmt.F234 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  have hj := hJ.isChartArc
  have hl : J.ρl ∈ J.arc μ := ⟨hj.2.2.2.1, Or.inl rfl⟩
  have hr : J.ρr ∈ J.arc μ := ⟨hj.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  have hlt := hF230 hj.2.2.2.2.2 _ hl _ hr (Or.inl ⟨rfl, hj.2.2.1.symm⟩)
  filter_upwards [hF211 P hP hμ hQ hC hj, hF210 P hP hμ hQ hC hj] with ω hbin hchain
  intro z g hg ρ hρ hlin
  have hs := (hbin z _ ⟨hj.1, hl⟩ _ ⟨hj.2.1, hr⟩ hlt g hg).mpr
    ⟨ρ, ⟨hρ.1, hρ.2, ConeConfinementAux.chart_r_mem_Icc hF230
      hj.2.2.2.1 hj.2.2.2.2.1 hj.2.2.2.2.2 hρ.2⟩, hlin⟩
  refine ⟨hs, ?_⟩
  intro hm ha hb he hext k
  have hc := (hchain z _ ⟨hj.1, hl⟩ _ ⟨hj.2.1, hr⟩ hlt).1
  have hne : ¬ Coalesce (C.G J.ρr ω z) (C.G J.rStar ω z) := by
    rcases hc with hc | hc
    · exact hc.2
    · intro h
      have hh := PartD.flowOrd_third h hc
      exact hh.left_ne_right rfl
  exact ConeConfinementAux.range_subset_wedge_of_cut_sandwich hm ha hb hg he hext
    hne hs.1 hs.2 (mem_range_self k)
end AhlbergHoffman.A2.PartF
