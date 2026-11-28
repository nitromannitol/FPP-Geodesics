/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpDiverge
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.MinMaxOrder
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Final
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.FinalDetour
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.BasicOrder
public import AhlbergHoffman.A2.PartA.Obligations.Variation

/-!
# Calibration from four-end nonalternation

Canonical approximants on both sides have
Busemann values approaching the passage time. A smaller value on the
intermediate ray would alternate with the opposite canonical value.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F553 (hF210 : Stmt.F210) (hF211 : Stmt.F211) (hF213 : Stmt.F213) : Stmt.F553 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  have hacc := (hF213 P hP hμ hQ hJ.isChartArc).1
  have hnQ := NonCoalescenceAux.neg_mem_net hQ hJ.1
  filter_upwards [ae_isMetricConfig P hP, hO,
    hF210 P hP hμ hQ hC hJ.isChartArc, hF211 P hP hμ hQ hC hJ.isChartArc,
    NonCoalescenceAux.ae_canon_net hQ hC, NonCoalescenceAux.ae_canon_net_mem_rays hQ hC,
    NonCoalescenceAux.ae_canon_net_isBusemann hQ hC] with ω hω hOω h210 h211 hnet hrays hbus
  intro ρ hρ g hg hgl z hpT hmT hnT B hB
  have hρD : ρ ∈ slopeSet P ∩ J.int μ := ⟨hρ.1.1, hρ.2⟩
  have ha := hacc hρ
  have := OneSidedLimitsAux.minMax_leftFilter_neBot ha.1
  have := OneSidedLimitsAux.minMax_rightFilter_neBot ha.2
  have hlimL := ((hOω ρ hρD 0 z).2.1 ha.1).2.1
  have hlimR := ((hOω ρ hρD 0 z).1.1 ha.2).2.1
  rw [hmT] at hlimL
  rw [hpT] at hlimR
  apply le_antisymm (abs_le.mp (R418.isBusemann_abs_le hB 0 z)).2
  by_contra hnot
  have hBt : B 0 z < (passageTime ω 0 z : ℝ) := lt_of_not_ge hnot
  obtain ⟨s, hsLow, hsT⟩ := exists_between (max_lt hBt hnT)
  have hQL : ∀ᶠ q in leftFilter μ Q J ρ, q ∈ Q ∩ J.arc μ :=
    mem_inf_of_right (mem_principal_self _)
  have hQR : ∀ᶠ q in rightFilter μ Q J ρ, q ∈ Q ∩ J.arc μ :=
    mem_inf_of_right (mem_principal_self _)
  have hsideL : ∀ᶠ q in leftFilter μ Q J ρ, Chart.r q < Chart.r ρ :=
    mem_inf_of_left (preimage_mem_comap self_mem_nhdsWithin)
  have hsideR : ∀ᶠ q in rightFilter μ Q J ρ, Chart.r ρ < Chart.r q :=
    mem_inf_of_left (preimage_mem_comap self_mem_nhdsWithin)
  obtain ⟨α, hαB, hαQ, hαρ⟩ :=
    ((hlimL.eventually (lt_mem_nhds hsT)).and (hQL.and hsideL)).exists
  obtain ⟨β, hβB, hβQ, hρβ⟩ :=
    ((hlimR.eventually (lt_mem_nhds hsT)).and (hQR.and hsideR)).exists
  have hαβ : Chart.r α < Chart.r β := hαρ.trans hρβ
  obtain ⟨hbase, hrβ, hβα, hαl, hlneg, hnegβ, hnβα, hnαl⟩ :=
    h210 0 α hαQ β hβQ hαβ
  have hinterval := (h211 0 α hαQ β hβQ hαβ g hg).mpr
    ⟨ρ, ⟨hρD.1, Chart.int_subset_arc μ J hρ.2, hαρ.le, hρβ.le⟩, hgl⟩
  have hposr := NonCoalescenceAux.not_coalesce_of_endsLT hbase
  have hposβ := NonCoalescenceAux.not_coalesce_of_endsLE hrβ hposr
  have hncβg : ¬ Coalesce (C.G β ω 0) g := by
    intro hc
    have heq := PartA.slope_eq_of_busemannLinearTo_coalesce ((hnet β hβQ.1).2 0) hgl hc
    rw [heq] at hρβ
    exact lt_irrefl _ hρβ
  have hncgα : ¬ Coalesce g (C.G α ω 0) := by
    intro hc
    have heq := PartA.slope_eq_of_busemannLinearTo_coalesce hgl ((hnet α hαQ.1).2 0) hc
    rw [heq] at hαρ
    exact lt_irrefl _ hαρ
  have ht1 := NonCoalescenceAux.endsCCW_of_endsLE hinterval.1 hncβg hposβ
  have hposg := NonCoalescenceAux.not_coalesce_of_endsLE hinterval.1 hposβ
  have ht2 := NonCoalescenceAux.endsCCW_of_endsLE hinterval.2 hncgα hposg
  have hleαneg : cutLE C J ω 0 (C.G α ω 0) (C.G (-J.ρl) ω 0) :=
    hαl.trans ((PartD.EndsLT.endsLE hlneg).trans
      (hnegβ.trans ((PartD.EndsLT.endsLE hnβα).trans hnαl)))
  have hαne : α ≠ -J.ρl := by
    intro heq
    have hh := hαQ.2
    rw [heq] at hh
    exact ConeConfinementAux.not_neg_mem_chart hJ.2.2.2.2.2.1
      (show J.ρl ∈ J.arc μ from ⟨hJ.2.2.2.1, Or.inl rfl⟩) hh
  have hncαneg : ¬ Coalesce (C.G α ω 0) (C.G (-J.ρl) ω 0) := fun hc =>
    hαne (PartA.slope_eq_of_busemannLinearTo_coalesce ((hnet α hαQ.1).2 0)
      ((hnet _ hnQ).2 0) hc)
  have ht3 := NonCoalescenceAux.endsCCW_of_endsLE hleαneg hncαneg
    (NonCoalescenceAux.not_coalesce_of_endsLT hβα)
  let r : Fin 4 → Ray := ![C.G β ω 0, g, C.G α ω 0, C.G (-J.ρl) ω 0]
  let b : Fin 4 → Vertex → Vertex → ℝ := ![C.B β ω, B, C.B α ω, C.B (-J.ρl) ω]
  have hr : ∀ i, r i ∈ rays ω (r i 0) := by
    intro i
    fin_cases i
    · simpa [r, (hrays β hβQ.1 0).1] using hrays β hβQ.1 0
    · simpa [r, hg.1] using hg
    · simpa [r, (hrays α hαQ.1 0).1] using hrays α hαQ.1 0
    · simpa [r, (hrays _ hnQ 0).1] using hrays _ hnQ 0
  have hb : ∀ i, IsBusemann ω (r i) (b i) := by
    intro i
    fin_cases i
    · exact hbus β hβQ.1 0
    · exact hB
    · exact hbus α hαQ.1 0
    · exact hbus _ hnQ 0
  have h012 : EndsCCW (r 0) (r 1) (r 2) := PartB.B10.inner ht1 ht2
  have h023 : EndsCCW (r 0) (r 2) (r 3) := PartB.B10.inner (PartB.B10.trans ht1 ht2) ht3
  have hnalt := PartA.not_busemann_alternate hω hr h012 h023 hb z 0 (-s)
  apply hnalt
  have hanti (i : Fin 4) : b i z 0 = - b i 0 z :=
    NonCoalescenceAux.busemann_antisymm (hb i) 0 z
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hanti]; exact neg_lt_neg hβB
  · rw [hanti]; exact neg_lt_neg ((le_max_left _ _).trans_lt hsLow)
  · rw [hanti]; exact neg_lt_neg hαB
  · rw [hanti]; exact neg_lt_neg ((le_max_right _ _).trans_lt hsLow)

end AhlbergHoffman.A2.PartF
