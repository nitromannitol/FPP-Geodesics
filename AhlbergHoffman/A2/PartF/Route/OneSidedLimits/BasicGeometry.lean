/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.BasicHomeomorph
public import AhlbergHoffman.A2.PartF.Route.Chart.DomainRotation
public import AhlbergHoffman.A2.PartF.Stmt.Chart

/-!
# Circular geometry of the chart cut

Source lines 208–210: separation keeps the reference slope outside the chart.
The clockwise quarter turn of the left endpoint selects the correct cut.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartA

namespace OneSidedLimitsAux

theorem ccw_insert_left {a b c d : Slope} (h : SlopeCCW a b d)
    (h' : SlopeCCW b c d) : SlopeCCW a b c :=
  (slopeCCW_trans h' h.rotate).rotate.rotate

theorem ccw_insert_right {a b c d : Slope} (h : SlopeCCW a b d)
    (h' : SlopeCCW b c d) : SlopeCCW a c d :=
  (slopeCCW_trans h.rotate.rotate h'.rotate.rotate).rotate

theorem ccw_neg {a b c : Slope} (h : SlopeCCW a b c) : SlopeCCW (-a) (-b) (-c) := by
  change ArgCCW (slopeNormal (-a)) (slopeNormal (-b)) (slopeNormal (-c))
  have hn (r : Slope) : slopeNormal (-r) = slopeNormal r * (-1) := by
    apply Complex.ext <;> simp [slopeNormal]
  rw [hn, hn, hn]
  exact (argCCW_mul_right_iff h.1 h.2.1 h.2.2.1 (by norm_num)).mpr h

theorem supporting_ne_neg_self {μ : PlaneNorm} {r : Slope} (hr : IsSupporting μ r) : r ≠ -r := by
  intro he
  obtain ⟨d, hd⟩ := Convex.IsSupporting.contactArc_nonempty hr
  have hd0 : d ≠ 0 := by
    intro he
    have hn := hd.1
    rw [he, norm_zero] at hn
    exact zero_ne_one hn
  have hp := Convex.pos_of_ne_zero μ.2 hd0
  have heq := congrArg (fun s : Slope => s d) he
  simp only [neg_apply] at heq
  linarith only [hp, hd.2, heq]

theorem reference_outside_chart {μ : PlaneNorm} {J : Chart}
    (he : IsSupporting μ J.rStar)
    (hsep : ∀ ρ ∈ J.arc μ, ∀ d ∈ contactArc μ J.rStar, ∀ d' ∈ contactArc μ ρ,
      7 * Real.pi / 18 ≤ InnerProductGeometry.angle d d' ∧
        7 * Real.pi / 18 ≤ InnerProductGeometry.angle d (-d')) :
    J.rStar ∉ J.arc μ ∧ -J.rStar ∉ J.arc μ := by
  obtain ⟨d, hd⟩ := Convex.IsSupporting.contactArc_nonempty he
  have hd0 : d ≠ 0 := by
    intro h
    have hn := hd.1
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  constructor
  · intro hm
    have hh := (hsep _ hm d hd d hd).1
    rw [InnerProductGeometry.angle_self hd0] at hh
    linarith [Real.pi_pos]
  · intro hm
    have hh := (hsep _ hm d hd (-d) (R418.Allrays.mem_contactArc_neg hd)).2
    rw [neg_neg, InnerProductGeometry.angle_self hd0] at hh
    linarith [Real.pi_pos]

theorem reference_quarter_order {μ : PlaneNorm} {J : Chart}
    (hl : IsSupporting μ J.ρl) (he : IsSupporting μ J.rStar)
    (hne : J.rStar ≠ J.ρl) (hnn : J.ρl ≠ -J.rStar) :
    SlopeCCW J.rStar J.ρl (-J.rStar) := by
  have hn : slopeNormal J.rStar = slopeNormal J.ρl * (-Complex.I) :=
    ChartAux.slopeNormal_rotateSlope J.ρl
  apply slopeCCW_of_two_nonneg_normal_dets he hl (R418.Allrays.isSupporting_neg he)
    hne hnn (supporting_ne_neg_self he)
  all_goals
    dsimp only [complexDet]
    have hnR := congrArg Complex.re hn
    have hnI := congrArg Complex.im hn
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_neg, mul_one,
      add_zero] at hnR hnI
    simp only [slopeNormal, neg_apply] at hnR hnI ⊢
    rw [hnR, hnI]
    nlinarith [sq_nonneg (J.ρl (toPlane (1, 0))), sq_nonneg (J.ρl (toPlane (0, 1)))]

theorem reference_chart_order {μ : PlaneNorm} {Q : Set Slope} {J : Chart}
    (hJ : IsChartArc μ Q J) (he : IsSupporting μ J.rStar) (hout : J.rStar ∉ J.arc μ) :
    SlopeCCW J.rStar J.ρr J.ρl := by
  have hl : J.ρl ∈ J.arc μ := ⟨hJ.2.2.2.1, Or.inl rfl⟩
  have hr : J.ρr ∈ J.arc μ := ⟨hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  have her : J.rStar ≠ J.ρr := fun h => hout (h ▸ hr)
  have hel : J.rStar ≠ J.ρl := fun h => hout (h ▸ hl)
  rcases slopeCCW_or_slopeCCW_of_supporting he hr.1 hl.1 her hJ.2.2.1.symm hel with h | h
  · exact h
  · exact False.elim (hout ⟨he, Or.inr (Or.inr h.rotate.rotate)⟩)

theorem reference_mem_order {μ : PlaneNorm} {J : Chart}
    (hbase : SlopeCCW J.rStar J.ρr J.ρl) {r : Slope} (hr : r ∈ J.arc μ)
    (hne : r ≠ J.ρl) : SlopeCCW J.rStar r J.ρl := by
  rcases hr.2 with h | h | h
  · exact False.elim (hne h)
  · simpa only [h] using hbase
  · exact ccw_insert_right hbase h

theorem chart_order_of_r_lt (hF230 : Stmt.F230) {μ : PlaneNorm} {Q : Set Slope} {J : Chart}
    (hJ : IsChartArc μ Q J) (hbase : SlopeCCW J.rStar J.ρr J.ρl)
    {r s : Slope} (hr : r ∈ J.arc μ) (hs : s ∈ J.arc μ) (hlt : Chart.r r < Chart.r s) :
    SlopeCCW J.rStar s r := by
  have hne : r ≠ s := fun h => (ne_of_lt hlt) (congrArg Chart.r h)
  have hsl : s ≠ J.ρl := by
    intro h
    have hb := ConeConfinementAux.chart_r_mem_Icc hF230 hJ.2.2.2.1 hJ.2.2.2.2.1
      hJ.2.2.2.2.2 hr
    rw [h] at hlt
    exact (not_lt_of_ge hb.1) hlt
  have hse := reference_mem_order hbase hs hsl
  by_cases hrl : r = J.ρl
  · simpa only [hrl] using hse
  have hsrl : SlopeCCW s r J.ρl := by
    rcases slopeCCW_or_slopeCCW_of_supporting hs.1 hr.1 hJ.2.2.2.1
      hne.symm hrl hsl with h | h
    · exact h
    · have hh := hF230 hJ.2.2.2.2.2 s hs r hr (Or.inr h.rotate.rotate)
      exact False.elim (lt_asymm hlt hh)
  exact ccw_insert_left hse hsrl

end OneSidedLimitsAux
end AhlbergHoffman.A2.PartF
