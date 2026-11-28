/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicGeometry
public import AhlbergHoffman.A2.Surface.Main.CyclicOrder
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Order

/-!
# The canonical cut-order chain

The chart geometry orders the normals; the
countable-family cyclic-order theorem transfers that order to the rays.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartA

namespace OneSidedLimitsAux

theorem reference_neg_mem_order {μ : PlaneNorm} {J : Chart}
    (hbase : SlopeCCW J.rStar J.ρr J.ρl)
    (hquarter : SlopeCCW J.rStar J.ρl (-J.rStar))
    {r : Slope} (hr : r ∈ J.arc μ) : SlopeCCW J.rStar (-J.rStar) (-r) := by
  have hneg : SlopeCCW J.rStar (-J.rStar) (-J.ρl) := by
    simpa only [neg_neg] using slopeCCW_rotate (slopeCCW_rotate (ccw_neg hquarter))
  by_cases hrl : r = J.ρl
  · simpa only [hrl] using hneg
  exact ccw_insert_left hneg (ccw_neg (reference_mem_order hbase hr hrl))

theorem neg_chart_order_of_r_lt (hF230 : Stmt.F230)
    {μ : PlaneNorm} {Q : Set Slope} {J : Chart} (hJ : IsChartArc μ Q J)
    (hbase : SlopeCCW J.rStar J.ρr J.ρl)
    (hquarter : SlopeCCW J.rStar J.ρl (-J.rStar))
    {r s : Slope} (hr : r ∈ J.arc μ) (hs : s ∈ J.arc μ) (hlt : Chart.r r < Chart.r s) :
    SlopeCCW J.rStar (-s) (-r) :=
  ccw_insert_right (reference_neg_mem_order hbase hquarter hr)
    (ccw_neg (chart_order_of_r_lt hF230 hJ hbase hr hs hlt))

end OneSidedLimitsAux

theorem Route.F210 (hF208 : Stmt.F208) (hF230 : Stmt.F230) : Stmt.F210 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  have hc := hJ.2.2.2.2.2
  have hl : J.ρl ∈ J.arc μ := ⟨hJ.2.2.2.1, Or.inl rfl⟩
  have hr : J.ρr ∈ J.arc μ := ⟨hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  obtain ⟨heQ, hsep⟩ := hF208 P hP hμ hQ hJ
  have he := isSupporting_of_isCanonicalFamily P hP μ hμ (hC _ (hQ.1 heQ)).1
  obtain ⟨hout, hnout⟩ := OneSidedLimitsAux.reference_outside_chart he hsep
  have hbase := OneSidedLimitsAux.reference_chart_order hJ he hout
  have hquarter := OneSidedLimitsAux.reference_quarter_order hl.1 he
    (fun h => hout (h ▸ hl)) (fun h => hnout (h ▸ hl))
  have hcross : SlopeCCW J.rStar J.ρl (-J.ρr) :=
    slopeCCW_trans hquarter (OneSidedLimitsAux.reference_neg_mem_order hbase hquarter hr)
  have hG : ∀ q ∈ Q, IsCanonicalFamily P (C.G q) q := fun q hq => (hC q (hQ.1 hq)).1
  filter_upwards [canonicalFamily_cyclic_order P hP Q hQ.2.1 C.G hG] with ω ho x α hα β hβ hlt
  have order (a : Slope) (ha : a ∈ Q) (b : Slope) (hb : b ∈ Q)
      (hab : SlopeCCW J.rStar a b) : cutLT C J ω x (C.G a ω x) (C.G b ω x) :=
    Or.inr ((ho x _ heQ a ha b hb).mpr hab)
  have weak (a : Slope) (ha : a ∈ Q) (b : Slope) (hb : b ∈ Q)
      (hab : a = b ∨ SlopeCCW J.rStar a b) : cutLE C J ω x (C.G a ω x) (C.G b ω x) := by
    rcases hab with rfl | hab
    · exact Or.inl (PartB.B07.coalesce_refl _)
    · exact (order a ha b hb hab).endsLE
  have boundα := ConeConfinementAux.chart_r_mem_Icc hF230 hl.1 hr.1 hc hα.2
  have boundβ := ConeConfinementAux.chart_r_mem_Icc hF230 hl.1 hr.1 hc hβ.2
  have right (r : Slope) (hm : r ∈ J.arc μ)
      (hb : Chart.r r ≤ Chart.r J.ρr) : J.ρr = r ∨ SlopeCCW J.rStar J.ρr r := by
    by_cases hh : J.ρr = r
    · exact Or.inl hh
    · refine Or.inr (OneSidedLimitsAux.chart_order_of_r_lt hF230 hJ hbase hm hr ?_)
      exact lt_of_le_of_ne hb (fun heq => hh (ConeConfinementAux.eq_of_chart_r_eq hr.1 hm.1
        (fun u hu => ConeConfinementAux.contact_vertical_pos hc hr hu)
        (fun u hu => ConeConfinementAux.contact_vertical_pos hc hm hu) heq.symm))
  have left (r : Slope) (hm : r ∈ J.arc μ)
      (hb : Chart.r J.ρl ≤ Chart.r r) : r = J.ρl ∨ SlopeCCW J.rStar r J.ρl := by
    by_cases hh : r = J.ρl
    · exact Or.inl hh
    · refine Or.inr (OneSidedLimitsAux.chart_order_of_r_lt hF230 hJ hbase hl hm ?_)
      exact lt_of_le_of_ne hb (fun heq => hh (ConeConfinementAux.eq_of_chart_r_eq hm.1 hl.1
        (fun u hu => ConeConfinementAux.contact_vertical_pos hc hm hu)
        (fun u hu => ConeConfinementAux.contact_vertical_pos hc hl hu) heq.symm))
  have negweak {a b : Slope} (ha : a ∈ Q) (hb : b ∈ Q)
      (haJ : a ∈ J.arc μ) (hbJ : b ∈ J.arc μ)
      (hab : Chart.r b ≤ Chart.r a) : cutLE C J ω x (C.G (-a) ω x) (C.G (-b) ω x) := by
    apply weak _ (ConeConfinementAux.neg_mem_slopeNet hQ ha)
      _ (ConeConfinementAux.neg_mem_slopeNet hQ hb)
    by_cases heq : a = b
    · exact Or.inl (congrArg Neg.neg heq)
    · apply Or.inr
      apply OneSidedLimitsAux.neg_chart_order_of_r_lt hF230 hJ hbase hquarter hbJ haJ
      exact lt_of_le_of_ne hab (fun he => heq (ConeConfinementAux.eq_of_chart_r_eq haJ.1 hbJ.1
        (fun u hu => ConeConfinementAux.contact_vertical_pos hc haJ hu)
        (fun u hu => ConeConfinementAux.contact_vertical_pos hc hbJ hu) he.symm))
  have hbrl := (ho x _ heQ _ hJ.2.1 _ hJ.1).mpr hbase
  refine ⟨Or.inl ⟨PartB.B07.coalesce_refl _, ?_⟩,
    weak _ hJ.2.1 _ hβ.1 (right β hβ.2 boundβ.2),
    order _ hβ.1 _ hα.1 (OneSidedLimitsAux.chart_order_of_r_lt hF230 hJ hbase hα.2 hβ.2 hlt),
    weak _ hα.1 _ hJ.1 (left α hα.2 boundα.1),
    order _ hJ.1 _ (ConeConfinementAux.neg_mem_slopeNet hQ hJ.2.1) hcross,
    negweak hJ.2.1 hβ.1 hr hβ.2 boundβ.2,
    order _ (ConeConfinementAux.neg_mem_slopeNet hQ hβ.1)
      _ (ConeConfinementAux.neg_mem_slopeNet hQ hα.1)
      (OneSidedLimitsAux.neg_chart_order_of_r_lt hF230 hJ hbase hquarter hα.2 hβ.2 hlt),
    negweak hα.1 hJ.1 hα.2 hl boundα.1⟩
  exact fun hh => PartB.B10.not_coalesce_left hbrl (coalesce_symmetric hh)

end AhlbergHoffman.A2.PartF
