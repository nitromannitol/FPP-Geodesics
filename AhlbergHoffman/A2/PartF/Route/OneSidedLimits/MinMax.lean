/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.MinMaxOrder
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.SidesChain
public import AhlbergHoffman.A2.Surface.Main.FixedSlopeUniqueness

/-!
# The minimum and maximum rays of a slope

At net points use the canonical value at a bad slope and fixed-slope uniqueness.
Elsewhere accumulation gives approximation on both sides. The label characterization and closed rooted
intervals identify the labels and extrema of the prefix limits.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartA

namespace OneSidedLimitsAux

theorem ae_minMax_net {P : Measure Config} {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) :
    ∀ᵐ ω ∂P, ∀ q ∈ Q, ∀ x : Vertex,
      C.G q ω x ∈ rays ω x ∧ BusemannLinearTo ω (C.G q ω x) q := by
  apply (ae_ball_iff hQ.2.1).mpr
  intro q hq
  filter_upwards [(hC q (hQ.1 hq)).1.1.2.1,
    ae_busemannLinearTo_all_roots (hC q (hQ.1 hq)).1] with ω hG hL x
  exact ⟨hG x, hL x⟩

theorem minMax_acc_of_not_mem_net (hF213 : Stmt.F213)
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {J : Chart} (hJ : IsChart P μ Q J) {ρ : Slope}
    (hρ : ρ ∈ slopeSet P ∩ J.int μ) (hn : ρ ∉ Q) :
    ρ ∈ accLeft μ (slopeSet P) Q J ∩ accRight μ (slopeSet P) Q J := by
  have h := hF213 P hP hμ hQ hJ.isChartArc
  constructor
  · by_contra ha
    exact hn (h.2.1 ⟨hρ, ha⟩).1
  · by_contra ha
    exact hn (h.2.2 ⟨hρ, ha⟩).1

theorem minMax_chart_injective {μ : PlaneNorm} {Q : Set Slope} {J : Chart}
    (hJ : IsChartArc μ Q J) :
    ∀ s ∈ J.arc μ, ∀ t ∈ J.arc μ, Chart.r s = Chart.r t → s = t := by
  intro s hs t ht he
  exact ConeConfinementAux.eq_of_chart_r_eq hs.1 ht.1
    (fun u hu => ConeConfinementAux.contact_vertical_pos hJ.2.2.2.2.2 hs hu)
    (fun u hu => ConeConfinementAux.contact_vertical_pos hJ.2.2.2.2.2 ht hu) he

end OneSidedLimitsAux

open OneSidedLimitsAux in
 theorem Route.F220 (hF210 : Stmt.F210) (hF211 : Stmt.F211) (hF213 : Stmt.F213)
    (hF218 : Stmt.F218) (hF219 : Stmt.F219) : Stmt.F220 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  have hcan : ∀ q ∈ Q, IsCanonicalFamily P (C.G q) q := fun q hq => (hC q (hQ.1 hq)).1
  filter_upwards [hF210 P hP hμ hQ hC hJ.isChartArc,
    hF211 P hP hμ hQ hC hJ.isChartArc,
    hF218 P hP hμ hQ hC hJ hO, hF219 P hP hμ hQ hC hJ hO,
    hO, ae_minMax_net hQ hC, fixed_slope_uniqueness P hP Q hQ.2.1 C.G hcan,
    ae_isMetricConfig P hP]
    with ω hchain hbin hbad hcal hspec hnet huniq hmetric
  intro ρ hρ x
  by_cases hn : ρ ∈ Q
  · have hb : ρ ∈ badSlopes μ (slopeSet P) Q ∩ J.int μ := ⟨Or.inr hn, hρ.2⟩
    have hp := (hbad ρ hb x x).1
    have hm := (hbad ρ hb x x).2.1
    have heq : ∀ g ∈ labelRays ω x ρ, g = C.G ρ ω x :=
      fun g hg => huniq ρ hn x g hg.1 hg.2
    rw [hp, hm]
    exact ⟨⟨hnet ρ hn x, fun g hg => by rw [heq g hg]; exact Or.inl (PartB.B07.coalesce_refl _)⟩,
      ⟨hnet ρ hn x, fun g hg => by rw [heq g hg]; exact Or.inl (PartB.B07.coalesce_refl _)⟩⟩
  · obtain ⟨hl, hr⟩ := minMax_acc_of_not_mem_net hF213 hP hμ hQ hJ hρ hn
    have hgp := (hcal ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.2.1 x
    have hgm := (hcal ρ hρ (O.Gm ρ ω, O.Bm ρ ω) (by simp)).2.2.1 x
    have hb : ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ, Chart.r a < Chart.r b →
        ∀ g ∈ rays ω x, (cutLE C J ω x (C.G b ω x) g ∧ cutLE C J ω x g (C.G a ω x)) ↔
          ∃ s ∈ J.closedBin μ a b, s ∈ slopeSet P ∧ BusemannLinearTo ω g s := by
      intro a ha b hb hab g hg
      constructor
      · intro hh
        obtain ⟨s, hs, hls⟩ := (hbin x a ha b hb hab g hg).mp hh
        exact ⟨s, hs.2, hs.1, hls⟩
      · rintro ⟨s, hs, hsD, hls⟩
        exact (hbin x a ha b hb hab g hg).mpr ⟨s, ⟨hsD, hs⟩, hls⟩
    have hne : ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ, Chart.r a < Chart.r b →
        C.G b ω x ≠ C.G J.rStar ω x := by
      intro a ha b hb hab he
      have hc := hchain x a ha b hb hab
      have hn := NonCoalescenceAux.not_coalesce_of_endsLE hc.2.1
        (NonCoalescenceAux.not_coalesce_of_endsLT hc.1)
      exact hn (he ▸ PartB.B07.coalesce_refl _)
    have h := minMax_of_limits (G := fun q => C.G q ω x)
      (L := fun g s => s ∈ slopeSet P ∧ BusemannLinearTo ω g s) hmetric
      (hnet J.rStar (NonCoalescenceAux.rStar_mem_net hQ hJ.1) x).1
      (fun q hq => (hnet q hq.1 x).1) (fun q hq => ⟨hQ.1 hq.1, (hnet q hq.1 x).2⟩)
      (fun _ _ _ hs ht => slope_eq_of_busemannLinearTo_coalesce hs.2 ht.2
        ⟨0, 0, fun _ => rfl⟩) hb hne
      (minMax_chart_injective hJ.isChartArc) hl hr hgp hgm
      (((hspec ρ hρ x x).1.1 hr).1) (((hspec ρ hρ x x).2.1 hl).1)
    exact ⟨⟨⟨hgp, h.1.1.2⟩, fun g hg => h.1.2 g hg.1 ⟨hρ.1, hg.2⟩⟩,
      ⟨⟨hgm, h.2.1.2⟩, fun g hg => h.2.2 g hg.1 ⟨hρ.1, hg.2⟩⟩⟩

end AhlbergHoffman.A2.PartF
