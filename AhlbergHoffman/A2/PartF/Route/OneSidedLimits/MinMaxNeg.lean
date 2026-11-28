/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.MinMax

/-!
# The minimum and maximum rays of the opposite slope

Apply the closed interval argument to the canonical
rays indexed by the negatives of the chart slopes, using the label characterization on the negative chart arc.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartA

open OneSidedLimitsAux in
 theorem Route.F221 (hF210 : Stmt.F210) (hF212 : Stmt.F212) (hF213 : Stmt.F213)
    (hF218 : Stmt.F218) (hF219 : Stmt.F219) : Stmt.F221 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  have hcan : ∀ q ∈ Q, IsCanonicalFamily P (C.G q) q := fun q hq => (hC q (hQ.1 hq)).1
  filter_upwards [hF210 P hP hμ hQ hC hJ.isChartArc,
    hF212 P hP hμ hQ hC hJ.isChartArc,
    hF218 P hP hμ hQ hC hJ hO, hF219 P hP hμ hQ hC hJ hO,
    hO, ae_minMax_net hQ hC, fixed_slope_uniqueness P hP Q hQ.2.1 C.G hcan,
    ae_isMetricConfig P hP]
    with ω hchain hbin hbad hcal hspec hnet huniq hmetric
  intro ρ hρ x
  by_cases hn : ρ ∈ Q
  · have hb : ρ ∈ badSlopes μ (slopeSet P) Q ∩ J.int μ := ⟨Or.inr hn, hρ.2⟩
    have hp := (hbad ρ hb x x).2.2.2.2.1
    have hm := (hbad ρ hb x x).2.2.2.2.2.1
    have heq : ∀ g ∈ labelRays ω x (-ρ), g = C.G (-ρ) ω x :=
      fun g hg => huniq (-ρ) (NonCoalescenceAux.neg_mem_net hQ hn) x g hg.1 hg.2
    rw [hp, hm]
    exact ⟨⟨hnet (-ρ) (NonCoalescenceAux.neg_mem_net hQ hn) x, fun g hg => by rw [heq g hg]; exact Or.inl (PartB.B07.coalesce_refl _)⟩,
      ⟨hnet (-ρ) (NonCoalescenceAux.neg_mem_net hQ hn) x, fun g hg => by rw [heq g hg]; exact Or.inl (PartB.B07.coalesce_refl _)⟩⟩
  · obtain ⟨hl, hr⟩ := minMax_acc_of_not_mem_net hF213 hP hμ hQ hJ hρ hn
    have hgp := (hcal ρ hρ (O.Gnp ρ ω, O.Bnp ρ ω) (by simp)).2.2.1 x
    have hgm := (hcal ρ hρ (O.Gnm ρ ω, O.Bnm ρ ω) (by simp)).2.2.1 x
    have hb : ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ, Chart.r a < Chart.r b →
        ∀ g ∈ rays ω x, (cutLE C J ω x (C.G (-b) ω x) g ∧ cutLE C J ω x g (C.G (-a) ω x)) ↔
          ∃ s ∈ J.closedBin μ a b, -s ∈ slopeSet P ∧ BusemannLinearTo ω g (-s) := by
      intro a ha b hb hab g hg
      constructor
      · intro hh
        obtain ⟨s, hs, hsb, hls⟩ := (hbin x a ha b hb hab g hg).mp hh
        exact ⟨-s, hsb, by simpa only [neg_neg] using hs,
          by simpa only [neg_neg] using hls⟩
      · rintro ⟨s, hs, hsD, hls⟩
        exact (hbin x a ha b hb hab g hg).mpr
          ⟨-s, hsD, by simpa only [neg_neg] using hs, hls⟩
    have hne : ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ, Chart.r a < Chart.r b →
        C.G (-b) ω x ≠ C.G J.rStar ω x := by
      intro a ha b hb hab he
      have hc := hchain x a ha b hb hab
      have hpre := PartD.EndsLE.trans hc.2.1
        (PartD.EndsLE.trans hc.2.2.1.endsLE
          (PartD.EndsLE.trans hc.2.2.2.1
            (PartD.EndsLE.trans hc.2.2.2.2.1.endsLE hc.2.2.2.2.2.1)))
      have hn := NonCoalescenceAux.not_coalesce_of_endsLE hpre
        (NonCoalescenceAux.not_coalesce_of_endsLT hc.1)
      exact hn (he ▸ PartB.B07.coalesce_refl _)
    have h := minMax_of_limits (G := fun q => C.G (-q) ω x)
      (L := fun g s => -s ∈ slopeSet P ∧ BusemannLinearTo ω g (-s)) hmetric
      (hnet J.rStar (NonCoalescenceAux.rStar_mem_net hQ hJ.1) x).1
      (fun q hq => (hnet (-q) (NonCoalescenceAux.neg_mem_net hQ hq.1) x).1)
      (fun q hq => ⟨hQ.1 (NonCoalescenceAux.neg_mem_net hQ hq.1),
        (hnet (-q) (NonCoalescenceAux.neg_mem_net hQ hq.1) x).2⟩)
      (fun _ _ _ hs ht => neg_injective
        (slope_eq_of_busemannLinearTo_coalesce hs.2 ht.2 ⟨0, 0, fun _ => rfl⟩)) hb hne
      (minMax_chart_injective hJ.isChartArc) hl hr hgp hgm
      (((hspec ρ hρ x x).1.1 hr).2.2.1) (((hspec ρ hρ x x).2.1 hl).2.2.1)
    exact ⟨⟨⟨hgp, h.1.1.2⟩, fun g hg => h.1.2 g hg.1 ⟨h.1.1.1, hg.2⟩⟩,
      ⟨⟨hgm, h.2.1.2⟩, fun g hg => h.2.2 g hg.1 ⟨h.2.1.1, hg.2⟩⟩⟩

end AhlbergHoffman.A2.PartF
