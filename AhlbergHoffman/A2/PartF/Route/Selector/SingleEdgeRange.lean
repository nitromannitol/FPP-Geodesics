/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Selector.SingleEdge
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicCharacterization
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.InteriorCylinder
public import AhlbergHoffman.A2.PartD.Route.DefectBasics

/-! # The cylinder range of the selector

A cylinder avoiding the two boundary prefixes stays strictly between their
ends. The closed-bin characterization and right-approaching net slopes
bound every label in the cylinder.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace SelectorAux

theorem prefix_ne_of_ne_cyl {ω : Config} {v : Vertex} {p : List Vertex} {g h : Ray}
    (hg : g ∈ PartD.cyl ω v p) (hp : p ≠ PartD.pathPrefix h p.length) : g ≠ h :=
  PartD.cutCylinder_ne_cut hp hg

end SelectorAux

theorem Route.F606 (hF211 : Stmt.F211) (hF220 : Stmt.F220) (hF210 : Stmt.F210)
    (hF230 : Stmt.F230) (hF213 : Stmt.F213) : Stmt.F606 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  have hcan : ∀ q ∈ Q, IsCanonicalFamily P (C.G q) q := fun q hq => (hC q (hQ.1 hq)).1
  have hL : J.ρl ∈ Q ∩ J.arc μ := ⟨hJ.1, hJ.2.2.2.1, Or.inl rfl⟩
  have hR : J.ρr ∈ Q ∩ J.arc μ := ⟨hJ.2.1, hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  filter_upwards [ae_isMetricConfig P hP, hF211 P hP hμ hQ hC hJ.isChartArc,
    hF220 P hP hμ hQ hC hJ hO, hF210 P hP hμ hQ hC hJ.isChartArc,
    NonCoalescenceAux.ae_canon_net hQ hC,
    fixed_slope_uniqueness P hP Q hQ.2.1 C.G hcan,
    (hcan _ hJ.1).1.2.1] with ω hω hbin hext hchain hnet huniq hlray
  intro v p ρ hρ hp hpp hpl γ hγ
  have hρJ := J.int_subset_arc μ hρ.2
  have hne := PartA.slopeCCW_pairwise_ne hρ.2.2
  have hC1 := hJ.2.2.2.2.2.1
  have hrL : Chart.r J.ρl < Chart.r ρ := hF230 hC1 _ hL.2 _ hρJ (Or.inl ⟨rfl, hne.2.1⟩)
  have hrR : Chart.r ρ < Chart.r J.ρr := hF230 hC1 _ hρJ _ hR.2 (Or.inr hρ.2.2)
  have hrLR := hrL.trans hrR
  have hgp := (hext ρ hρ v).1.1
  have hgm := (hext ρ hρ v).2.1
  have hfull (g : Ray) (hg : g ∈ labelRays ω v ρ) :=
    (hbin v _ hL _ hR hrLR g hg.1).mpr ⟨ρ, ⟨hρ.1, hρJ, hrL.le, hrR.le⟩, hg.2⟩
  have hpmin := hfull _ hgp
  have hmmin := hfull _ hgm
  have hbase := hchain v _ hL _ hR hrLR
  have hRn : ¬ Coalesce (C.G J.ρr ω v) (C.G J.rStar ω v) :=
    NonCoalescenceAux.not_coalesce_of_endsLT hbase.1
  have hpn := NonCoalescenceAux.not_coalesce_of_endsLE hpmin.1 hRn
  have hmn := NonCoalescenceAux.not_coalesce_of_endsLE hmmin.1 hRn
  have hmc : O.Gm ρ ω v ∈ PartD.cyl ω v p := by
    rw [← hp]
    exact PartD.mem_cyl_pathPrefix hgm.1 p.length
  have hpm : ¬ Coalesce (O.Gp ρ ω v) (O.Gm ρ ω v) := by
    intro hc
    have he := PartD.eq_of_coalesce_rays_proof hω hgp.1 hgm.1 hc
    exact (SelectorAux.prefix_ne_of_ne_cyl hmc hpp) he.symm
  have hml : ¬ Coalesce (O.Gm ρ ω v) (C.G J.ρl ω v) := fun hc =>
    hne.2.1 (PartA.slope_eq_of_busemannLinearTo_coalesce hgm.2 ((hnet _ hJ.1).2 v) hc)
  have hpgml := OneSidedLimitsAux.endsCCW_of_cut_interval hpn hpm hml
    ((hext ρ hρ v).1.2 _ hgm) hmmin.2
  have hplc : ¬ Coalesce (O.Gp ρ ω v) (C.G J.ρl ω v) := fun hc =>
    hne.2.1 (PartA.slope_eq_of_busemannLinearTo_coalesce hgp.2 ((hnet _ hJ.1).2 v) hc)
  have hEpl := NonCoalescenceAux.endsCCW_of_endsLE hpmin.2 hplc hpn
  have hmiddle := PartD.forall_endsCCW_of_mem_cyl hω hgp.1 (hlray v) hpgml hmc hpp hpl γ hγ
  have hlo : cutLT C J ω v (O.Gp ρ ω v) γ :=
    Or.inr (PartB.B10.outer hEpl hmiddle)
  have hhi : cutLT C J ω v γ (C.G J.ρl ω v) :=
    Or.inr ((PartA.endsCCW_trans hEpl.rotate.rotate hmiddle.rotate.rotate).rotate)
  obtain ⟨σ, hσ, hlin⟩ := (hbin v _ hL _ hR hrLR γ hγ.1).mp
    ⟨PartD.EndsLE.trans hpmin.1 hlo.endsLE, hhi.endsLE⟩
  have hσne : σ ≠ J.ρl := by
    intro he
    have heq := huniq _ hJ.1 v γ hγ.1 (he ▸ hlin)
    exact (SelectorAux.prefix_ne_of_ne_cyl hγ hpl) heq
  have hσL : Chart.r J.ρl < Chart.r σ :=
    OneSidedLimitsAux.chart_r_lt_of_le_of_ne hC1 hL.2 hσ.2.1 hσ.2.2.1 hσne.symm
  have hσq : ∀ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q → Chart.r σ ≤ Chart.r q := by
    intro q hq hrq
    have hqp := ((hbin v _ hL q hq (hrL.trans hrq) _ hgp.1).mpr
      ⟨ρ, ⟨hρ.1, hρJ, hrL.le, hrq.le⟩, hgp.2⟩).1
    obtain ⟨τ, hτ, hτlin⟩ := (hbin v _ hL q hq (hrL.trans hrq) γ hγ.1).mp
      ⟨PartD.EndsLE.trans hqp hlo.endsLE, hhi.endsLE⟩
    have he := PartA.busemannLinearTo_unique hτlin hlin
    exact he ▸ hτ.2.2.2
  have hσρ : Chart.r σ ≤ Chart.r ρ := by
    by_cases hacc : ρ ∈ accRight μ (slopeSet P) Q J
    · by_contra hnot
      have hlt := lt_of_not_ge hnot
      obtain ⟨q, hq, hrq, hqσ⟩ := hacc.2.2 ((Chart.r σ - Chart.r ρ) / 2) (by linarith)
      have := hσq q hq hrq
      linarith
    · have hρQ := ((hF213 P hP hμ hQ hJ.isChartArc).2.2 ⟨hρ, hacc⟩).1
      have heq := huniq ρ hρQ v _ hgp.1 hgp.2
      have hρnet : ρ ∈ Q ∩ J.arc μ := ⟨hρQ, hρJ⟩
      obtain ⟨τ, hτ, hτlin⟩ := (hbin v _ hL ρ hρnet hrL γ hγ.1).mp
        ⟨by rw [← heq]; exact hlo.endsLE, hhi.endsLE⟩
      have he := PartA.busemannLinearTo_unique hτlin hlin
      exact he ▸ hτ.2.2.2
  exact ⟨hlo, hhi, σ, hσ.1, hlin, hσ.2.1, hσL, hσρ⟩

end AhlbergHoffman.A2.PartF
