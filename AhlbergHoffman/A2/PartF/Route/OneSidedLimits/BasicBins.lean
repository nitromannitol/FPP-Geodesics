/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicGeometry
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits

/-!
# Closed chart bins and circular intervals

Source line 212. Within the chart the horizontal coordinate and the clockwise
normal order agree, including the two endpoints of every closed bin.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartA

namespace OneSidedLimitsAux

theorem ccw_inner {a b c d : Slope} (h : SlopeCCW a b c) (h' : SlopeCCW a c d) :
    SlopeCCW b c d :=
  (slopeCCW_trans h'.rotate h.rotate.rotate).rotate.rotate

theorem chart_r_lt_of_le_of_ne {μ : PlaneNorm} {J : Chart} (hc : J.C1 μ)
    {r s : Slope} (hr : r ∈ J.arc μ) (hs : s ∈ J.arc μ)
    (hle : Chart.r r ≤ Chart.r s) (hne : r ≠ s) : Chart.r r < Chart.r s := by
  apply lt_of_le_of_ne hle
  intro he
  exact hne (ConeConfinementAux.eq_of_chart_r_eq hr.1 hs.1
    (fun u hu => ConeConfinementAux.contact_vertical_pos hc hr hu)
    (fun u hu => ConeConfinementAux.contact_vertical_pos hc hs hu) he)

theorem chart_left_endpoint_order (hF230 : Stmt.F230)
    {μ : PlaneNorm} {Q : Set Slope} {J : Chart} (hJ : IsChartArc μ Q J)
    {α β : Slope} (hα : α ∈ J.arc μ) (hβ : β ∈ J.arc μ)
    (hlt : Chart.r α < Chart.r β) :
    (α = J.ρl ∧ β ≠ J.ρl) ∨ SlopeCCW β α J.ρl := by
  have hβα : β ≠ α := fun h => (ne_of_lt hlt) (congrArg Chart.r h.symm)
  have hβl : β ≠ J.ρl := by
    intro h
    have hb := ConeConfinementAux.chart_r_mem_Icc hF230 hJ.2.2.2.1 hJ.2.2.2.2.1
      hJ.2.2.2.2.2 hα
    rw [h] at hlt
    exact (not_lt_of_ge hb.1) hlt
  by_cases hαl : α = J.ρl
  · exact Or.inl ⟨hαl, hβl⟩
  rcases slopeCCW_or_slopeCCW_of_supporting hβ.1 hα.1 hJ.2.2.2.1 hβα hαl hβl with h | h
  · exact Or.inr h
  · exact False.elim (lt_asymm hlt (hF230 hJ.2.2.2.2.2 β hβ α hα (Or.inr h.rotate.rotate)))

theorem mem_closedBin_iff (hF230 : Stmt.F230)
    {μ : PlaneNorm} {Q : Set Slope} {J : Chart} (hJ : IsChartArc μ Q J)
    (hbase : SlopeCCW J.rStar J.ρr J.ρl)
    {α β r : Slope} (hα : α ∈ J.arc μ) (hβ : β ∈ J.arc μ)
    (hlt : Chart.r α < Chart.r β) (hr : IsSupporting μ r) :
    r ∈ J.closedBin μ α β ↔ r = α ∨ r = β ∨ SlopeCCW β r α := by
  constructor
  · intro hm
    by_cases hra : r = α
    · exact Or.inl hra
    by_cases hrb : r = β
    · exact Or.inr (Or.inl hrb)
    apply Or.inr ∘ Or.inr
    have har := chart_r_lt_of_le_of_ne hJ.2.2.2.2.2 hα hm.1 hm.2.1 (fun he => hra he.symm)
    have hrb' := chart_r_lt_of_le_of_ne hJ.2.2.2.2.2 hm.1 hβ hm.2.2 hrb
    exact ccw_inner (chart_order_of_r_lt hF230 hJ hbase hm.1 hβ hrb')
      (chart_order_of_r_lt hF230 hJ hbase hα hm.1 har)
  · rintro (rfl | rfl | ho)
    · exact ⟨hα, le_rfl, hlt.le⟩
    · exact ⟨hβ, hlt.le, le_rfl⟩
    have hend := chart_left_endpoint_order hF230 hJ hα hβ hlt
    have hm := ConeConfinementAux.chart_subarc_mem hβ hr hend ho
    have hrl : (α = J.ρl ∧ r ≠ J.ρl) ∨ SlopeCCW r α J.ρl := by
      rcases hend with ⟨hαl, -⟩ | hend
      · exact Or.inl ⟨hαl, fun he => (slopeCCW_pairwise_ne ho).2.1 (he.trans hαl.symm)⟩
      · exact Or.inr (ccw_inner ho hend)
    have hbrl : SlopeCCW β r J.ρl := by
      rcases hend with ⟨hαl, -⟩ | hend
      · simpa only [hαl] using ho
      · exact slopeCCW_trans ho hend
    exact ⟨hm, (hF230 hJ.2.2.2.2.2 α hα r hm hrl).le,
      (hF230 hJ.2.2.2.2.2 r hm β hβ (Or.inr hbrl)).le⟩

end OneSidedLimitsAux
end AhlbergHoffman.A2.PartF
